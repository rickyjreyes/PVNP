"""Summarize a semantic-audit log produced by `audit/semantic/SemanticAudit.lean`.

The lean4-trojan-horse inspector emits one `TROJAN_JSON` event per visited declaration, with its
type, value and metadata dependencies, and one event per candidate finding. The driver audits a
single bundle definition, `auditRoots`, whose value references every terminal root, with the
bounded traversal `#trojan_audit_bounded`: the inspector's checks run per declaration in three
phases (`premises`, `type`, `value`), each under a fresh heartbeat budget. A phase that exhausts
its budget is retried once under a larger one (a `retried` event); a `value` phase that fails
again gets a third attempt under the final budget; and a phase that fails every attempt is an
`analysis_error` event naming the phase, followed by a `structural` event for a weaker,
non-normalizing lambda check whose findings carry the suffix `_structural`. A phase with only a
structural check stays unknown. This script rebuilds
the dependency graph from the node events and computes the transitive closure of each root. It
then reports, per root:

* the number of declarations reached and the axioms among them;
* analysis errors, and missing, unsafe or partial dependencies;
* candidate findings grouped by rule, listed in full for `PVNP` declarations and counted elsewhere.

Exit status is nonzero when a hard check fails:

* an axiom outside `propext`, `Classical.choice` and `Quot.sound` (including `sorryAx`) is reached;
* a dependency is missing, unsafe or partial;
* the audit has no `end` event, the log has no contract check, or a contract check reports a
  mismatch;
* a `PVNP` declaration has a `trivial_conclusion`, `empty_or_false_premise`,
  `conclusion_present_as_premise` or `tautological_root_conclusion` finding that is not listed in
  `ADJUDICATED`;
* the `premises` phase, which carries the first three rules, is unknown for a `PVNP` theorem;
* the root-statement rule did not run on the bundle, or checked no entry (the `root_statements`
  event). That rule reports a listed terminal statement of the form `a ↔ a`, `a = a`, `a ∨ ¬ a`
  or `¬ a ∨ a`, with the two sides compared syntactically.

Candidate findings of the lambda and predicate rules are reported but do not fail the run. They
flag constant functions, which are common and legitimate (for example the accept flag of a
constant machine), and each one has to be read in context. Unknown is not zero: analysis errors
are printed and counted.

Usage (from `lean/`):

    SEMANTIC_AUDIT_LOG=semantic-events.log lake env lean audit/semantic/SemanticAudit.lean > semantic-stdout.log
    python3 audit/semantic/summarize.py semantic-stdout.log semantic-events.log [--json out.json]

The contract events are on standard output; the traversal writes its events to the file named
by `SEMANTIC_AUDIT_LOG`. Several logs are read as one event stream.
"""
import argparse
import json
import sys
from collections import Counter, defaultdict, deque

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
HARD_RULES = {"trivial_conclusion", "empty_or_false_premise", "conclusion_present_as_premise",
              "tautological_root_conclusion"}
BUNDLE_SUFFIX = "auditRoots"
# PVNP declarations whose hard-rule findings were read and adjudicated as intended:
# (declaration, rule) -> reason. Empty unless a finding has been reviewed.
ADJUDICATED = {}


def _lines(paths):
    for path in paths:
        with open(path, encoding="utf-8", errors="replace") as f:
            yield from f


def parse(paths):
    nodes = {}
    findings = defaultdict(list)
    starts, ends, contracts, missing, errors = [], [], [], [], []
    phases = defaultdict(set)
    retried = []
    structural = []
    root_statements = []
    for line in _lines(paths):
        if not line.startswith("TROJAN_JSON "):
            continue
        try:
            ev = json.loads(line[len("TROJAN_JSON "):])
        except json.JSONDecodeError:
            errors.append("<truncated event line>")
            continue
        kind = ev.get("event")
        if kind == "node":
            deps = set(ev.get("type_dependencies", [])) | set(ev.get("value_dependencies", [])) \
                | set(ev.get("metadata_dependencies", []))
            nodes[ev["declaration"]] = {"kind": ev.get("kind"), "deps": deps,
                                        "value_deps": ev.get("value_dependencies", []),
                                        "unsafe": ev.get("unsafe", False),
                                        "partial": ev.get("partial", False)}
        elif kind == "finding":
            findings[ev["declaration"]].append((ev["rule"], ev.get("location", "")))
        elif kind == "start":
            starts.append(ev)
        elif kind == "end":
            ends.append(ev)
        elif kind == "contract":
            contracts.append(ev)
        elif kind == "missing":
            missing.append(ev["declaration"])
        elif kind == "analysis_error":
            errors.append(ev["declaration"])
            phases[ev["declaration"]].add(ev.get("phase", "all"))
        elif kind == "retried":
            retried.append((ev["declaration"], ev.get("phase", "all"), ev.get("budget")))
        elif kind == "structural":
            structural.append((ev["declaration"], ev.get("phase", "all"), bool(ev.get("complete"))))
        elif kind == "root_statements":
            root_statements.append((ev.get("root"), ev.get("checked", 0)))
    return (nodes, findings, starts, ends, contracts, missing, errors, phases, retried, structural,
            root_statements)


def roots_of(starts, nodes):
    roots = []
    for ev in starts:
        r = ev["root"]
        if r.endswith(BUNDLE_SUFFIX) and r in nodes:
            roots.extend(d for d in nodes[r]["value_deps"]
                         if nodes.get(d, {}).get("kind") == "theorem")
        else:
            roots.append(r)
    return roots


def closure(root, nodes):
    seen = {root}
    queue = deque([root])
    while queue:
        n = queue.popleft()
        for d in nodes.get(n, {}).get("deps", ()):
            if d not in seen:
                seen.add(d)
                queue.append(d)
    return seen


def summarize(nodes, findings, starts, ends, contracts, missing, errors, phases, retried=(),
              structural=(), root_statements=()):
    failures = []
    if not starts or len(ends) != len(starts):
        failures.append("audit did not finish (start/end events do not match)")
    # The root-statement rule must have run on every bundle root and checked at least one entry.
    # A walk that finds no entries reports nothing, which would look like a clean result.
    checked = {r: c for r, c in root_statements}
    for ev in starts:
        r = ev["root"]
        if r.endswith(BUNDLE_SUFFIX) and not checked.get(r):
            failures.append(f"root statements of {r} were not checked")
    if missing:
        failures.append(f"missing declarations: {missing[:5]}")
    if not contracts:
        failures.append("the log contains no contract checks")
    for c in contracts:
        if not c.get("definitionally_equal"):
            failures.append(f"contract mismatch: {c.get('root')}")
    if "<truncated event line>" in errors:
        failures.append("the log contains a truncated event line")
    error_set = set(errors)
    report = []
    for root in roots_of(starts, nodes):
        reach = closure(root, nodes)
        axioms = sorted(n for n in reach if nodes.get(n, {}).get("kind") == "axiom")
        bad = [a for a in axioms if a not in ALLOWED_AXIOMS]
        unsafe = sorted(n for n in reach if nodes.get(n, {}).get("unsafe"))
        partial = sorted(n for n in reach if nodes.get(n, {}).get("partial"))
        absent = sorted(n for n in reach if n not in nodes)
        if bad:
            failures.append(f"{root}: non-standard axioms {bad}")
        if unsafe or partial or absent:
            failures.append(f"{root}: unsafe {unsafe[:5]} partial {partial[:5]} absent {absent[:5]}")
        pvnp, other = defaultdict(set), Counter()
        for n in reach:
            for rule, loc in findings.get(n, ()):
                if rule in ("axiom_dependency", "unsafe_dependency", "partial_dependency"):
                    continue
                if n.startswith("PVNP."):
                    pvnp[rule].add((n, loc))
                else:
                    other[rule] += 1
        for rule in HARD_RULES:
            for n, loc in sorted(pvnp.get(rule, ())):
                if (n, rule) not in ADJUDICATED:
                    failures.append(f"{root}: {rule} at {n} ({loc}) not adjudicated")
        unknown_premises = sorted(n for n in reach if n.startswith("PVNP.")
                                  and nodes.get(n, {}).get("kind") == "theorem"
                                  and phases.get(n, set()) & {"premises", "all"})
        if unknown_premises:
            failures.append(f"{root}: hard rules unknown (premises phase) at {unknown_premises[:5]}")
        report.append({
            "root": root,
            "declarations_reached": len(reach),
            "pvnp_declarations_reached": sum(1 for n in reach if n.startswith("PVNP.")),
            "axioms": axioms,
            "analysis_errors": sorted(reach & error_set),
            "pvnp_analysis_errors": {n: sorted(phases[n]) for n in sorted(reach & error_set)
                                     if n.startswith("PVNP.")},
            "pvnp_findings": {k: sorted(v) for k, v in sorted(pvnp.items())},
            "other_findings": dict(sorted(other.items())),
        })
    return report, failures


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("logs", nargs="+")
    ap.add_argument("--json", help="write the per-root summary as JSON")
    args = ap.parse_args(argv)
    parsed = parse(args.logs)
    (nodes, findings, starts, ends, contracts, missing, errors, phases, retried, structural,
     root_statements) = parsed
    report, failures = summarize(*parsed)
    budgets = sorted({ev.get("node_budget") for ev in starts if "node_budget" in ev})
    retry_budgets = sorted({ev.get("retry_budget") for ev in starts if "retry_budget" in ev})
    final_budgets = sorted({ev.get("final_budget") for ev in starts if "final_budget" in ev})
    on_final = [r for r in retried if r[2] is not None and r[2] in final_budgets]
    print(f"declarations visited: {len(nodes)}; unknown phases: {len(errors)} "
          f"({len(set(errors))} declarations); missing: {len(missing)}; budget per phase: {budgets}")
    print(f"phases completed on retry: {len(retried)} ({len(on_final)} under the final budget); "
          f"retry budget: {retry_budgets}; final budget: {final_budgets}")
    print(f"unknown phases with a completed structural check: "
          f"{sum(1 for s in structural if s[2])} of {len(errors)}")
    print(f"root statements checked for tautologies: "
          f"{', '.join(f'{r}: {c}' for r, c in root_statements) or 'none'}")
    print(f"contracts checked: {len(contracts)}; all definitionally equal: "
          f"{bool(contracts) and all(c.get('definitionally_equal') for c in contracts)}")
    print(f"roots: {len(report)}")
    for r in report:
        pv = {k: len(v) for k, v in r["pvnp_findings"].items()}
        print(f"- {r['root']}: reaches {r['declarations_reached']} "
              f"({r['pvnp_declarations_reached']} PVNP); axioms {r['axioms']}; "
              f"unknown {len(r['analysis_errors'])} (PVNP {len(r['pvnp_analysis_errors'])}); "
              f"PVNP candidates {pv or 0}; "
              f"other candidates {sum(r['other_findings'].values())}")
    if args.json:
        with open(args.json, "w", encoding="utf-8") as f:
            json.dump({"declarations_visited": len(nodes),
                       "analysis_errors": {n: sorted(p) for n, p in sorted(phases.items())},
                       "retried": sorted(retried, key=lambda r: (r[0], r[1])),
                       "structural": sorted(structural),
                       "root_statements": dict(root_statements),
                       "contracts": contracts, "roots": report, "failures": failures}, f, indent=1)
    for msg in failures:
        print("FAIL:", msg, file=sys.stderr)
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
