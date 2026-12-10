/* Consistency tests for the PVNP formalization dashboard (Node 18+, no dependencies).
 * Run from anywhere in a full-history checkout: node pvnp/dashboard/check.js
 * Every figure asserted here is recomputed from the claim rows; none is read from a stored total. */
"use strict";
const fs = require("node:fs");
const path = require("node:path");
const vm = require("node:vm");
const assert = require("node:assert/strict");
const { parseInventory } = require("./inventory.js");
const build = require("./build.js");
const app = require("./app.js");

const ROOT = path.resolve(__dirname, "..", "..");
const read = rel => build.normalizeNewlines(fs.readFileSync(path.join(ROOT, rel), "utf8"));
let passed = 0;
function test(name, fn) {
  try { fn(); passed++; }
  catch (e) { console.error(`FAIL ${name}\n  ${e.message}`); process.exitCode = 1; }
}

/* 1. data.js is a fresh build of the versioned sources, and loads as the browser loads it. */
const fresh = build.serialize(build.generate());
test("Windows CRLF is accepted but source changes are not", () => {
  assert.equal(build.normalizeNewlines(fresh.replace(/\n/g, "\r\n")), fresh);
  assert.notEqual(build.normalizeNewlines(fresh + "modified"), fresh);
  const md = read("pvnp/proofs/manuscript-lean-inventory.md");
  assert.equal(
    build.generate({ inventory: md.replace(/\n/g, "\r\n") }).inventory.blob,
    build.generate({ inventory: md }).inventory.blob,
    "inventory Git blob must not depend on the Windows checkout line endings"
  );
});
test("data.js is up to date", () =>
  assert.equal(read("pvnp/dashboard/data.js"), fresh, "data.js is stale: run node pvnp/dashboard/build.js"));
const sandbox = { window: {} };
vm.runInNewContext(fresh, sandbox);
const d = JSON.parse(JSON.stringify(sandbox.window.PVNP_DATA)); /* normalize objects from the vm realm */
const claim = id => d.claims.find(c => c.id === id);

/* 2. Current coverage, recomputed from the 91 rows. */
test("current totals", () => {
  const s = app.summarize(d.claims, "current");
  assert.equal(s.total, 91);
  assert.deepEqual({ ...s.counts }, { Exact: 79, Restricted: 3, Refuted: 5, Open: 3, Interpretive: 1 });
  assert.equal(app.percent(s.counts.Exact, s.total), "86.8%");
  assert.equal(s.counts.Exact + s.counts.Refuted, 84);
  assert.equal(app.percent(84, 91), "92.3%");
  const parts = { I: [41, 30, 3, 5, 3, 0, "73.2%"], II: [28, 28, 0, 0, 0, 0, "100.0%"], III: [22, 21, 0, 0, 0, 1, "95.5%"] };
  for (const [p, [t, e, r, f, o, i, pct]] of Object.entries(parts)) {
    const g = s.parts[p];
    assert.deepEqual([g.total, g.counts.Exact, g.counts.Restricted, g.counts.Refuted, g.counts.Open, g.counts.Interpretive],
      [t, e, r, f, o, i], "Part " + p);
    assert.equal(app.percent(g.counts.Exact, g.total), pct, "Part " + p + " percentage");
  }
  assert.deepEqual(app.reconcile(d), []);
});

/* 3. Historical snapshot is derived from git history and preserved. */
test("original snapshot 70/2/11/8", () => {
  const s = app.summarize(d.claims, "historical");
  assert.deepEqual({ ...s.counts }, { Exact: 70, Restricted: 2, Refuted: 11, Open: 8, Interpretive: 0 });
  assert.deepEqual([s.parts.I.counts.Exact, s.parts.I.counts.Refuted], [26, 8]);
  assert.deepEqual([s.parts.II.counts.Exact, s.parts.II.counts.Refuted], [23, 3]);
  assert.deepEqual([s.parts.III.counts.Exact, s.parts.III.counts.Refuted], [21, 0]);
  assert.match(d.historical.commit, /^eaf8fa0/);
});

/* 4. Individual statuses and amendments. */
test("amended claims: Exact now, Refuted originally, counterexamples retained", () => {
  const amended = ["II-7", "II-8", "II-17", "I-10", "I-12", "I-13", "I-20"];
  assert.deepEqual(d.claims.filter(c => c.amended).map(c => c.id).sort(), [...amended].sort());
  for (const id of amended) {
    const c = claim(id);
    assert.equal(c.status, "Exact", id);
    assert.equal(c.historical.status, "Refuted", id + " original");
    assert.ok(c.amended.scope.length > 40, id + " scope note");
    for (const cx of c.amended.counterexamples) {
      const hit = Object.values(c.refs).flat().find(r => r.name.endsWith("." + cx));
      assert.ok(hit, `${id}: counterexample ${cx} linked`);
      assert.match(hit.url, /\/blob\/(?:main|[0-9a-f]{40})\/lean\/PVNP\/.+\.lean#L\d+$/);
    }
  }
  for (const id of ["I-25", "I-26", "I-27", "I-28"]) {
    assert.equal(claim(id).status, "Refuted", id);
    assert.equal(app.statusIn(claim(id), "historical"), "Refuted", id + " original");
  }
  assert.equal(claim("I-11").status, "Restricted", "I-11");
  /* II-10: proved for the original two-phase machine in PR #73; the row text had been corrected by PR #45. */
  assert.equal(claim("II-10").status, "Exact", "II-10");
  assert.equal(claim("II-10").historical.status, "Restricted", "II-10 original");
  assert.equal(claim("II-10").formalized.pr, 73);
  assert.equal(claim("II-10").formalized.decl, "TwoPhasePolynomialWriter.originalWM_decides");
  assert.equal(claim("II-10").formalized.from, "Restricted");
  assert.equal(claim("II-10").formalized.to, "Exact");
  assert.ok(claim("II-10").formalized.restated.length > 40);
  for (const n of ["originalWindowCode_fp", "originalInputCode_fp", "originalWM_first_answer"])
    assert.ok(Object.values(claim("II-10").refs).flat().some(r => r.name === "TwoPhasePolynomialWriter." + n && r.audited), "II-10 links audited " + n);
  const open = v => d.claims.filter(c => app.statusIn(c, v) === "Open").map(c => c.id);
  assert.deepEqual(open("current"), open("historical").filter(id => !["II-24", "I-31", "I-37", "I-3", "III-22"].includes(id)));
  /* I-37: Phase XXIII original-scope audit retains the revised spatial theorem. */
  assert.equal(claim("I-37").status, "Restricted", "I-37");
  assert.equal(claim("I-37").historical.status, "Open", "I-37 original");
  assert.deepEqual(claim("I-37").formalized,
    { pr: 95, decl: "SpatialLocking.sat_iff_locked", from: "Open", to: "Restricted" });
  for (const n of ["sat_iff_locked", "locked_iff", "frozen_flow_preserves_locks", "no_attracting_locks"])
    assert.ok(Object.values(claim("I-37").refs).flat().some(r => r.name === "SpatialLocking." + n && r.audited), "I-37 links audited " + n);
  for (const n of ["toroidal_locking_iff_unsat", "locks_iff_sat_iff", "naive_toroidal_locking_fails"])
    assert.ok(Object.values(claim("I-37").refs).flat().some(r => r.name === "InterwovenSAT." + n && r.audited), "I-37 links audited " + n);
  /* I-3: Restricted in PR #95: static criterion and exhaustive device proved, energy descent refuted. */
  assert.equal(claim("I-3").status, "Restricted", "I-3");
  assert.equal(claim("I-3").historical.status, "Open", "I-3 original");
  assert.deepEqual(claim("I-3").formalized,
    { pr: 95, decl: "SATDynamics.sat_iff_corner_sweep", from: "Open", to: "Restricted" });
  for (const n of ["energy_monotone_trapped", "no_corner_preparation_decides"])
    assert.ok(Object.values(claim("I-3").refs).flat().some(r => r.name === "SATDynamics." + n && r.audited), "I-3 links audited " + n);
  /* III-22: an editorial reclassification; the remark asserts no theorem. */
  assert.equal(claim("III-22").status, "Interpretive", "III-22");
  assert.equal(claim("III-22").historical.status, "Open", "III-22 original");
  assert.equal(claim("III-22").reclassified.from, "Open");
  assert.equal(claim("III-22").reclassified.to, "Interpretive");
  assert.equal(claim("III-22").formalized, undefined, "III-22 names no proof");
  /* I-31: refuted for the frozen trajectory class in PR #78; the hypothesis text is unchanged. */
  assert.equal(claim("I-31").status, "Refuted", "I-31");
  assert.equal(claim("I-31").historical.status, "Open", "I-31 original");
  assert.deepEqual(claim("I-31").formalized,
    { pr: 78, decl: "SeparatorFrozen.no_uniform_separator_price", from: "Open", to: "Refuted" });
  for (const n of ["no_uniform_separator_price", "stripe_device_violates", "no_uniform_price_modulus", "layer_price"])
    assert.ok(Object.values(claim("I-31").refs).flat().some(r => r.name === "SeparatorFrozen." + n && r.audited), "I-31 links audited " + n);
  assert.deepEqual(claim("II-24").formalized, { pr: 54, decl: "PartIIManuscript.conditional_np_safety", from: "Open", to: "Exact" });
  assert.equal(claim("II-24").conditional.kind, "open");
});

test("I-10, I-12 and I-20 keep their scope limitations", () => {
  assert.match(claim("I-10").details, /unproved/);
  assert.match(claim("I-12").details, /NOT proved/);
  assert.match(claim("I-20").details, /not a construction lower bound/);
  for (const id of ["I-10", "I-12"]) assert.equal(claim(id).conditional.kind, "open", id);
});

/* 5. Conditional Exact claims are labelled, never shown as unconditional. */
test("conditional annotations", () => {
  const n = app.conditionalCounts(d.claims);
  assert.deepEqual({ ...n }, { open: 15, model: 6 });
  for (const c of d.claims.filter(c => c.conditional)) {
    assert.equal(c.status, "Exact", c.id);
    assert.ok(c.conditional.note.length > 30, c.id);
  }
  for (const id of ["I-1", "I-4", "I-19", "II-16"]) assert.equal(claim(id).conditional.kind, "open", id);
  assert.equal(claim("I-36").conditional, undefined, "I-36 is unconditional");
});

/* 6. Phase X supporting results: 11 statements, kernel-checked on main, linked, audited. */
test("Phase X supporting results", () => {
  assert.equal(d.supporting.length, 46);
  assert.equal(new Set(d.supporting.map(s => s.decl)).size, 46);
  const sha = d.verification.main.sha;
  for (const s of d.supporting) {
    assert.equal(s.audited, true, s.decl);
    assert.ok(s.url.includes(`/blob/${d.lean.links_ref}/`) && /#L\d+$/.test(s.url), s.decl);
    const src = read(s.file).split("\n")[s.line - 1];
    assert.match(src, new RegExp(`^theorem ${s.decl.split(".").pop()}\\b`), s.decl + " at recorded line");
    assert.match(read("lean/audit/AxiomAudit.lean"), new RegExp(`#print axioms PVNP\\.${s.decl.replace(/\./g, "\\.")}\\n`));
  }
  for (const want of ["circuit_first", "circuit_size", "P_TM_subset_PPoly", "circuit_good", "verifier_family",
    "NP_projects_to_SAT", "SAT_circuit_lower_iff", "instanceWord_mem", "matrix_time", "quadratic_arbitrarily_large", "matrix_promise_circuit"])
    assert.ok(d.supporting.some(s => s.decl.endsWith("." + want)), want);
  assert.match(sha, /^[0-9a-f]{40}$/);
});

/* 7. The integrated toroidal modules are checked in the current tree. */
test("finite toroidal scope", () => {
  assert.equal(d.pending.length, 0);
  for (const name of ["odd_encRing_not_SAT", "even_encRing_mem_SAT"]) {
    const theorem = d.supporting.find(s => s.decl === `ToroidalDiagonal.${name}`);
    assert.ok(theorem.audited && theorem.file.endsWith("ToroidalDiagonal.lean"), name);
  }
  assert.equal(claim("I-37").status, "Restricted");
});

/* 8. Open obligations carry no percentage; SATLowerBound is the central one. */
test("open obligations", () => {
  assert.equal(d.open.length, 4);
  assert.ok(d.open.some(o => o.title === "Superpolynomial physical resources for SAT"));
  const central = d.open.filter(o => o.central);
  assert.equal(central.length, 1);
  assert.equal(central[0].title, "CrossingSAT.SATLowerBound");
  assert.match(central[0].decls[0].url, /CrossingSAT\.lean#L\d+$/);
  for (const o of d.open) assert.ok(!/%/.test(JSON.stringify(o)), o.title + " has no percentage");
  assert.ok(d.supporting.some(s => s.decl === "CookLevin.Gen.satLowerBound_iff_P_ne_NP"));
  assert.ok(d.open.some(o => /P_TM ≠ NP_TM/.test(o.title)));
  /* Phase XXXIII: the open classical question links its Π₂ normal form, and the unconditional
     diagonal bound is a supporting result, not a separation. */
  const classical = d.open.find(o => o.title === "Classical P_TM ≠ NP_TM");
  assert.ok(classical.decls.some(x => x.name === "WellPosed.P_ne_NP_iff_forall_exists"));
  for (const name of ["WellPosed.P_ne_NP_iff_forall_exists", "WellPosed.hierDiag_not_mem_P_TM"])
    assert.ok(d.supporting.some(s => s.decl === name && s.audited), name);
  /* Phase XXXIV: the classical question links the exact relationship of I-2, I-16 and I-32; the
     mechanism and invariant refutations are supporting results, and I-2, I-16, I-32 stay Open. */
  assert.ok(classical.decls.some(x => x.name === "ObligationCore.obligations_core"));
  for (const name of ["ObligationCore.obligations_core", "InterferenceOrder.WaveDevice.not_decides",
    "CubeInterface.bigInterface_not_useful"])
    assert.ok(d.supporting.some(s => s.decl === name && s.audited), name);
  for (const id of ["I-2", "I-16", "I-32"]) assert.equal(claim(id).status, "Open", id);
  /* Phase XXXV: the unified obstruction results are supporting results; the classical question
     links the invariance–separation theorem, and I-2, I-16, I-32 stay Open. */
  assert.ok(classical.decls.some(x => x.name === "RepresentationInvariance.separating_invariant_iff"));
  for (const name of ["RepresentationInvariance.separating_invariant_iff", "ResourceTransfer.four_properties_iff",
    "GeometricConfinement.meshGrowth_iff", "LocalityBarrier.grid_barrier", "ResourceTransfer.mem_P_TM_iff_oneBit",
    "ObstructionGraph.obstruction_graph"])
    assert.ok(d.supporting.some(s => s.decl === name && s.audited), name);
});

/* 9. Every Lean name in the inventory resolves, except listed non-declarations. */
test("Lean declaration links", () => {
  assert.deepEqual(d.unresolved_lean_names, ["pair x w"], "only notation is left unlinked");
  for (const c of d.claims.filter(c => c.status !== "Open"))
    assert.ok(Object.keys(c.refs).length, `${c.id} (${c.status}) links at least one Lean declaration`);
  assert.equal(claim("III-2").same_as, "III-1");
  assert.equal(claim("I-26").same_as, "I-25");
});

/* 10. The page is self-contained and makes no network requests. */
test("static page", () => {
  const html = read("pvnp/dashboard/index.html"), js = read("pvnp/dashboard/app.js");
  assert.deepEqual([...html.matchAll(/<script[^>]*src="([^"]+)"/g)].map(m => m[1]), ["./data.js", "./app.js"]);
  assert.ok(!/fetch\(|XMLHttpRequest/.test(js), "app.js does not fetch");
  assert.match(html, /not progress toward proving P ≠ NP/);
});

/* 11. Guards reject inconsistent sources. */
test("parser and generator guards", () => {
  const md = read("pvnp/proofs/manuscript-lean-inventory.md");
  assert.throws(() => parseInventory(md.replace("| I-25 |", "| I-999 |")), /missing claim I-25/);
  assert.throws(() => parseInventory(md.replace("| **Total** | **91** |", "| **Total** | **92** |")), /Total row/);
  assert.throws(() => parseInventory(md.replace(/^\| Part II \| 28 \| 28 \|/m, "| Part II | 28 | 25 |")), /Part II/);
  const reg = JSON.parse(read("pvnp/dashboard/results.json"));
  const clone = () => JSON.parse(JSON.stringify(reg));
  let r = clone(); r.amendments = r.amendments.filter(a => a.id !== "I-12");
  assert.throws(() => build.generate({ registry: r }), /registered amendments/);
  r = clone(); r.formalizations[0].decl = "PartIIManuscript.no_np_complete_decider";
  assert.throws(() => build.generate({ registry: r }), /formalization must preserve/);
  /* II-10's row text differs from the original snapshot, which is accepted only with a recorded reason. */
  r = clone(); delete r.formalizations.find(f => f.id === "II-10").restated;
  assert.throws(() => build.generate({ registry: r }), /formalization must preserve/);
  r = clone(); r.formalizations = r.formalizations.filter(f => f.id !== "II-10");
  assert.throws(() => build.generate({ registry: r }), /registered amendments/);
  /* A refutation must name its target status. */
  r = clone(); delete r.formalizations.find(f => f.id === "I-31").to;
  assert.throws(() => build.generate({ registry: r }), /formalization must preserve/);
  r = clone(); r.conditional.open["I-25"] = "a refuted claim cannot be conditional-exact";
  assert.throws(() => build.generate({ registry: r }), /not Exact/);
  r = clone(); delete r.conditional.open["I-19"];
  assert.throws(() => build.generate({ registry: r }), /neither annotated nor exempted: I-19/);
  /* An editorial reclassification must end in Interpretive and record its reason. */
  r = clone(); r.reclassifications[0].reason = "short";
  assert.throws(() => build.generate({ registry: r }), /editorial reclassification/);
  r = clone(); r.reclassifications[0].to = "Exact";
  assert.throws(() => build.generate({ registry: r }), /editorial reclassification/);
  r = clone(); r.reclassifications = [];
  assert.throws(() => build.generate({ registry: r }), /registered amendments/);
  /* A Restricted formalization must still link its audited theorem. */
  r = clone(); r.formalizations.find(f => f.id === "I-3").decl = "InterwovenSAT.Fxor_sat";
  assert.throws(() => build.generate({ registry: r }), /formalization must preserve/);
  r = clone(); r.historical.expected.Exact = 77;
  assert.throws(() => build.generate({ registry: r }), /historical snapshot/);
  r = clone(); r.supporting[0].decl = "TMBooleanTableau.no_such_theorem";
  assert.throws(() => build.generate({ registry: r }), /not found/);
  r = clone(); r.amendments[0].counterexamples.push("no_such_counterexample");
  assert.throws(() => build.generate({ registry: r }), /no_such_counterexample/);
  const tampered = JSON.parse(JSON.stringify(d));
  tampered.claims.find(c => c.id === "I-25").status = "Exact";
  assert.deepEqual(app.reconcile(tampered), ["current inventory", "original snapshot"]);
  tampered.claims.find(c => c.id === "I-25").status = "Refuted";
  tampered.claims.find(c => c.id === "II-7").historical.status = "Exact";
  assert.deepEqual(app.reconcile(tampered), ["original snapshot"]);
});

if (!d.lean.matches_verified)
  console.warn("Note: lean/ differs from the last recorded verified commit; declaration links point to main.");
if (process.exitCode) console.error(`${passed} test groups passed; failures above.`);
else console.log(`Dashboard check PASS (${passed} groups): 91 claims; 79 Exact (86.8%), 3 Restricted, 5 Refuted, 3 Open, 1 Interpretive; 84 resolved (92.3%); original 70/2/11/8; SATLowerBound open.`);
