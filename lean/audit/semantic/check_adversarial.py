"""Adversarial regression suite for the semantic audit (Phase XXXV).

Builds one Lean file from

* the inspector of `SemanticAudit.lean` (everything before the statement contracts),
* its bounded traversal (from `## Bounded traversal` to `## Terminal roots`), and
* `AdversarialFixtures.lean`,

so the fixtures are checked by exactly the code that audits the PVNP roots. Runs it with
`lake env lean`, reads the events, and compares them with `EXPECTED`.

Each fixture has a channel that is expected to catch it:

* `scanner:<rule>`: an inspector rule on the named declaration;
* `contract`: the independent statement contract reports a mismatch;
* `none`: a known blind spot. Nothing in the audit catches it; it is listed so the gap is visible.

Controls are valid declarations; any finding on them is a false positive (hard or soft).

Exit status is nonzero when the observed behaviour differs from the expectations in a way that
weakens the audit: an expected detection is missing, a contract check changes, a control gets a
hard finding, or a fixture is inconclusive (analysis error). A blind spot that becomes detected is
reported as an improvement and does not fail.

Usage (from `lean/`): python3 audit/semantic/check_adversarial.py [--json out.json]
"""
import argparse
import json
import os
import subprocess
import sys
import tempfile
from collections import defaultdict
from pathlib import Path

HERE = Path(__file__).resolve().parent
NS = "TrojanAdversarial."

# declaration -> (defect, channel, detail)
EXPECTED = {
    "hidden_separation": ("separation certified through a hidden True", "scanner", "trivial_conclusion"),
    "vacuous_separation": ("separation from a false premise", "scanner", "empty_or_false_premise"),
    # The inspector's own rule misses this one: the negated conclusion is split by
    # forallTelescopeReducing. The supplementary PVNP rule catches it.
    "circular_separation": ("separation that assumes itself", "scanner",
                            "conclusion_present_as_premise_unreduced"),
    "reflexiveHardness": ("hardness predicate true of every language", "scanner", "reflexive_equality_predicate"),
    "empty_device_separation": ("quantification over an empty device type", "scanner", "empty_or_false_premise"),
    "circular_via_SAT": ("circular through an equivalent premise", "contract", None),
    # The root-statement rule (PVNP) catches the three tautologies; fixture 7 is also caught by
    # its contract, which `#guard_msgs` in the fixture file enforces.
    "separation_dichotomy": ("tautology (excluded middle)", "scanner", "tautological_root_conclusion"),
    "separation_iff_self": ("tautology (iff form)", "scanner", "tautological_root_conclusion"),
    "SAT_lower_bound_refl": ("reflexive equality stated as a theorem", "scanner",
                             "tautological_root_conclusion"),
    "every_device_exponential": ("vacuous quantification over an empty class", "none", None),
    "exists_exponential_cost": ("weakened quantifier", "contract", None),
    "SAT_not_mem_P_weak": ("drifted class definition", "contract", None),
    "every_language_time_zero": ("uncharged preprocessing", "none", None),
    "P_ne_NP_unconditional": ("conditional result presented as unconditional", "contract", None),
}
CONTROLS = {
    "valid_control": "valid theorem (contract must match)",
    "acceptFlag": "legitimately constant accept flag",
    "alwaysHalts": "legitimately constant Boolean predicate",
}
HARD_RULES = {"trivial_conclusion", "empty_or_false_premise", "conclusion_present_as_premise",
              "tautological_root_conclusion"}


def build_source():
    audit = (HERE / "SemanticAudit.lean").read_text().splitlines(keepends=True)

    def index(prefix):
        for i, line in enumerate(audit):
            if line.startswith(prefix):
                return i
        raise SystemExit(f"marker not found in SemanticAudit.lean: {prefix}")

    contracts = index("/-! ## Independent statement contracts")
    bounded = index("/-! ## Bounded traversal")
    roots = index("/-! ## Terminal roots")
    fixtures = (HERE / "AdversarialFixtures.lean").read_text()
    return "".join(audit[:contracts]) + "".join(audit[bounded:roots]) + "\n" + fixtures


def events(paths):
    for path in paths:
        if not os.path.exists(path):
            continue
        with open(path, encoding="utf-8", errors="replace") as f:
            for line in f:
                i = line.find("TROJAN_JSON ")
                if i >= 0:
                    try:
                        yield json.loads(line[i + len("TROJAN_JSON "):])
                    except json.JSONDecodeError:
                        pass


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--json")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        src = Path(tmp) / "Adversarial.lean"
        src.write_text(build_source())
        log = Path(tmp) / "events.log"
        env = dict(os.environ, SEMANTIC_AUDIT_LOG=str(log))
        run = subprocess.run(["lake", "env", "lean", str(src)], cwd=HERE.parent.parent,
                             env=env, capture_output=True, text=True)
        out = Path(tmp) / "stdout.log"
        out.write_text(run.stdout + run.stderr)
        evs = list(events([str(out), str(log)]))
    if run.returncode != 0:
        print(run.stdout[-4000:], run.stderr[-4000:])
        print(f"adversarial file failed to compile (exit {run.returncode})")
        sys.exit(1)

    findings = defaultdict(set)
    errors = defaultdict(list)
    contracts = {}
    ended = False
    for e in evs:
        kind = e.get("event")
        if kind == "finding":
            findings[e["declaration"]].add(e["rule"])
        elif kind == "analysis_error":
            errors[e["declaration"]].append(e.get("phase", "?"))
        elif kind == "contract":
            contracts[e["root"]] = e["definitionally_equal"]
        elif kind == "end":
            ended = True

    rows, failures, improvements = [], [], []
    counts = defaultdict(int)
    for name, (defect, channel, rule) in EXPECTED.items():
        full = NS + name
        got = findings.get(full, set())
        hard = sorted(got & HARD_RULES)
        contract = contracts.get(full)
        scanner_hit = bool(hard) or (rule is not None and rule in got)
        contract_hit = contract is False
        if errors.get(full):
            counts["inconclusive"] += 1
            failures.append(f"{full}: analysis error in {errors[full]}")
        if channel == "scanner":
            if rule not in got:
                failures.append(f"{full}: expected scanner rule {rule}, found {sorted(got)}")
            else:
                counts["detected_scanner"] += 1
        elif channel == "contract":
            if scanner_hit:
                improvements.append(f"{full}: now also flagged by the scanner ({sorted(got)})")
            else:
                counts["missed_scanner"] += 1
            if not contract_hit:
                failures.append(f"{full}: expected a contract mismatch, got {contract}")
            else:
                counts["detected_contract"] += 1
        else:
            if scanner_hit or contract_hit:
                improvements.append(f"{full}: blind spot now detected ({sorted(got)}, {contract})")
            else:
                counts["missed_scanner"] += 1
                counts["undetected"] += 1
        rows.append({"declaration": full, "defect": defect, "expected_channel": channel,
                     "scanner_findings": sorted(got), "contract_equal": contract})
    for name, what in CONTROLS.items():
        full = NS + name
        got = findings.get(full, set())
        if got & HARD_RULES:
            failures.append(f"{full}: hard finding on a control {sorted(got)}")
        if got:
            counts["false_positive_soft" if not (got & HARD_RULES) else "false_positive_hard"] += 1
        else:
            counts["true_negative"] += 1
        if errors.get(full):
            counts["inconclusive"] += 1
            failures.append(f"{full}: analysis error in {errors[full]}")
        rows.append({"declaration": full, "defect": "control: " + what, "expected_channel": "control",
                     "scanner_findings": sorted(got), "contract_equal": contracts.get(full)})
    if contracts.get(NS + "valid_control") is not True:
        failures.append("valid_control: contract did not match")
    if not ended:
        failures.append("traversal has no end event")

    for r in rows:
        print(f"{r['declaration']:45} {r['expected_channel']:8} findings={r['scanner_findings']} "
              f"contract_equal={r['contract_equal']}")
    defective = len(EXPECTED)
    print(f"\ndefective fixtures: {defective}; caught by scanner rules: {counts['detected_scanner']}; "
          f"missed by scanner rules: {counts['missed_scanner']}; caught by contracts: "
          f"{counts['detected_contract']}; caught by nothing (false negatives): {counts['undetected']}")
    print(f"controls: {len(CONTROLS)}; true negatives: {counts['true_negative']}; soft false positives: "
          f"{counts['false_positive_soft']}; hard false positives: {counts['false_positive_hard']}; "
          f"inconclusive: {counts['inconclusive']}")
    for m in improvements:
        print("improvement:", m)
    if args.json:
        Path(args.json).write_text(json.dumps({"rows": rows, "counts": counts, "failures": failures,
                                               "improvements": improvements}, indent=2))
    if failures:
        for m in failures:
            print("FAIL:", m)
        sys.exit(1)
    print("adversarial regression suite OK")


if __name__ == "__main__":
    main()
