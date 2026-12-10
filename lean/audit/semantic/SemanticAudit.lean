import PVNP
import Lean

/-!
# Semantic audit of the terminal theorems (lean4-trojan-horse methodology)

Run from `lean/`:

    lake env lean audit/semantic/SemanticAudit.lean > semantic-audit.log
    python3 audit/semantic/summarize.py semantic-audit.log

The inspector (namespace `TrojanAudit`; commands `#trojan_audit`, `#trojan_contract`,
`#trojan_counterexample`) is copied verbatim from `rickyjreyes/lean4-trojan-horse`, file
`lean/TrojanAudit.lean` at commit 827819b9b392cc46171063703165e70b2a8fb250 (SHA-256 of the file:
2254b9977400db28bb79f0406a1a5e3f3a5a1ce85114f8d2eeba094b8f1a422a); only the `import Lean` line is
moved to the top of this file.  The inspector does not depend on anything in this repository.
Its findings are candidates for review, never verdicts; `summarize.py` reports them per root
and the adjudication is in `pvnp/proofs/phase-xxxiii-well-posedness.md`.
-/

open Lean Meta Elab Command
namespace TrojanAudit

def emit (fields : List (String × Json)) : MetaM Unit := do
  liftM <| IO.println ("TROJAN_JSON " ++ (Json.mkObj fields).compress)

def names (xs : Array Name) : Json := toJson (xs.map Name.toString)

def kind (ci : ConstantInfo) : String :=
  match ci with
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "definition"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quotient"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"

def metadataDeps (ci : ConstantInfo) : Array Name :=
  match ci with
  | .inductInfo v => v.ctors.toArray
  | .ctorInfo v => #[v.induct]
  | .recInfo v => v.all.toArray
  | _ => #[]

def named (e : Expr) (s : String) : Bool :=
  match e with
  | .const n _ => n.toString == s
  | _ => false

def truthKind (e : Expr) : Option String :=
  if named e "True" || named e "Bool.true" then some "constant_true"
  else if named e "False" || named e "Bool.false" then some "constant_false"
  else none

/-- A reflexive equality is universally satisfied even when no literal True appears.
    Definitional equality of both sides is tested with symbolic inputs. -/
def classify (e : Expr) : MetaM (Option String) := do
  if let some t := truthKind e then return some t
  let args := e.getAppArgs
  if named e.getAppFn "Eq" && args.size == 3 then
    if ← withTransparency .all <| isDefEq args[1]! args[2]! then
      return some "reflexive_equality_predicate"
  return none

def finding (n : Name) (rule location : String) : MetaM Unit :=
  emit [("event", toJson "finding"), ("declaration", toJson n.toString),
    ("rule", toJson rule), ("location", toJson location), ("status", toJson "candidate")]

/-- Apply symbolic inputs and reduce aliases, rather than testing example inputs. -/
def inspectPredicate (n : Name) (ci : ConstantInfo) (v : Expr) : MetaM Unit := do
  forallTelescopeReducing ci.type fun xs result => do
    let result ← withTransparency .all <| whnf result
    if result == mkSort Level.zero || named result "Bool" then
      let body ← withTransparency .all <| whnf (mkAppN v xs)
      if let some tag ← classify body then
        let before ← ppExpr (mkAppN v xs)
        let after ← ppExpr body
        emit [("event", toJson "finding"), ("declaration", toJson n.toString),
          ("rule", toJson tag), ("location", toJson "definition_result_after_unfolding"),
          ("status", toJson "candidate"), ("before", toJson (toString before)),
          ("after", toJson (toString after)), ("symbolic_inputs", toJson xs.size)]

/-- Search elaborated subexpressions including structure fields and let expressions. -/
def inspectExpr (n : Name) (location : String) (expr : Expr) : MetaM Unit := do
  let mut stack := #[expr]
  let mut seen : Std.HashSet Expr := {}
  let mut direct := false
  let mut reduced := false
  let mut negative := false
  let mut negativeReduced := false
  while !stack.isEmpty do
    let e := stack.back!
    stack := stack.pop
    if seen.contains e then continue
    seen := seen.insert e
    match e with
    | .lam _ d b _ =>
      if let some tag := truthKind b then
        if tag == "constant_true" then direct := true else negative := true
      if !e.hasLooseBVars then
        let t ← lambdaTelescope e fun _ body => do
          let body ← withTransparency .all <| whnf body
          pure (truthKind body)
        if let some tag := t then
          if tag == "constant_true" then reduced := true else negativeReduced := true
      stack := (stack.push d).push b
    | .forallE _ d b _ => stack := (stack.push d).push b
    | .app f a => stack := (stack.push f).push a
    | .letE _ t v b _ => stack := ((stack.push t).push v).push b
    | .mdata _ b => stack := stack.push b
    | .proj _ _ b => stack := stack.push b
    | _ => pure ()
  if direct then finding n "constant_true_lambda" location
  if negative then finding n "constant_false_lambda" location
  if reduced then finding n "constant_true_lambda_normalized" location
  if negativeReduced then finding n "constant_false_lambda_normalized" location

def inspectTheorem (n : Name) (ci : ConstantInfo) : MetaM Unit := do
  forallTelescopeReducing ci.type fun xs result => do
    let result ← withTransparency .all <| whnf result
    if named result "True" then finding n "trivial_conclusion" "type"
    for x in xs do
      let ty ← inferType x
      let ty ← withTransparency .all <| whnf ty
      if named ty "False" || named ty "Empty" || named ty "PEmpty" then
        finding n "empty_or_false_premise" "type"
      if (← isProp ty) && ty == result then
        finding n "conclusion_present_as_premise" "type"

/-- Transitive type, value and kernel metadata dependencies. No namespace whitelist. -/
def audit (root : Name) : MetaM Unit := do
  let env ← getEnv
  unless (env.find? root).isSome do
    throwError "Unknown audit root {root}"
  let rootInfo ← getConstInfo root
  let statement ← ppExpr rootInfo.type
  emit [("event", toJson "start"), ("root", toJson root.toString),
    ("statement", toJson (toString statement))]
  let mut queue := #[root]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut i := 0
  let mut failures := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    match env.find? n with
    | none =>
      failures := failures + 1
      emit [("event", toJson "missing"), ("declaration", toJson n.toString)]
    | some ci =>
      let typeDeps := ci.type.getUsedConstants
      let value := ci.value? (allowOpaque := true)
      let valueDeps := match value with
        | some v => v.getUsedConstants
        | none => #[]
      let extra := metadataDeps ci
      emit [("event", toJson "node"), ("declaration", toJson n.toString),
        ("kind", toJson (kind ci)), ("unsafe", toJson ci.isUnsafe),
        ("partial", toJson ci.isPartial), ("type_dependencies", names typeDeps),
        ("value_dependencies", names valueDeps), ("metadata_dependencies", names extra)]
      for dep in typeDeps ++ valueDeps ++ extra do
        unless seen.contains dep do
          seen := seen.insert dep
          queue := queue.push dep
      if kind ci == "axiom" then finding n "axiom_dependency" "declaration"
      if ci.isUnsafe then finding n "unsafe_dependency" "declaration"
      if ci.isPartial then finding n "partial_dependency" "declaration"
      try
        inspectExpr n "type" ci.type
        if let some v := value then
          inspectExpr n "value" v
          if kind ci == "definition" || kind ci == "opaque" then
            inspectPredicate n ci v
        if kind ci == "theorem" then inspectTheorem n ci
      catch _ =>
        failures := failures + 1
        emit [("event", toJson "analysis_error"), ("declaration", toJson n.toString)]
  emit [("event", toJson "end"), ("root", toJson root.toString),
    ("visited", toJson queue.size), ("analysis_errors", toJson failures)]

elab "#trojan_audit " target:ident : command => do
  liftTermElabM <| audit target.getId

/-- Definitional comparison to a separately authored proposition in this environment. -/
elab "#trojan_contract " target:ident " : " expected:term : command => do
  liftTermElabM do
    let ci ← getConstInfo target.getId
    let e ← Term.elabTerm expected (some (mkSort Level.zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasMVar then throwError "Contract contains unresolved metavariables"
    let ok ← withTransparency .all <| isDefEq ci.type e
    emit [("event", toJson "contract"), ("root", toJson target.getId.toString),
      ("definitionally_equal", toJson ok)]
    unless ok do throwError "Independent contract mismatch"

/-- Check a concrete proposed countermodel with Lean's ordinary decidable proof,
    not native_decide. The two propositions must be closed and independently
    specified by the reviewer. Failure to find a proof is not a positive verdict. -/
elab "#trojan_counterexample " actual:term " against " intended:term : command => do
  elabCommand (← `(example : $actual ∧ ¬ $intended := by decide))
  liftTermElabM do
    let a ← Term.elabTerm actual (some (mkSort Level.zero))
    let p ← Term.elabTerm intended (some (mkSort Level.zero))
    Term.synthesizeSyntheticMVarsNoPostponing
    let a ← ppExpr (← instantiateMVars a)
    let p ← ppExpr (← instantiateMVars p)
    emit [("event", toJson "counterexample"), ("actual", toJson (toString a)),
      ("intended", toJson (toString p)), ("checked", toJson true)]


end TrojanAudit

set_option maxHeartbeats 0

/-! ## Independent statement contracts (quantifier drift, E08)

Each expected proposition is written out here, independently of the theorem's source text,
with the repository's definitions unfolded where they are abbreviations.  `#trojan_contract`
fails the run on any mismatch. -/

#trojan_contract PVNP.CookLevin.Gen.satLowerBound_iff_P_ne_NP :
  PVNP.Discrete.SATV.SAT_dense ∉ PVNP.Discrete.P_TM ↔ PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM

#trojan_contract PVNP.CookLevin.Gen.SAT_mem_P_TM_iff :
  PVNP.Discrete.SATV.SAT_dense ∈ PVNP.Discrete.P_TM ↔ PVNP.Discrete.P_TM = PVNP.Discrete.NP_TM

#trojan_contract PVNP.WellPosed.P_ne_NP_iff_forall_exists :
  PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM ↔
    ∀ (c : List Bool) (k : ℕ), ∃ x : List Bool, PVNP.WellPosed.R c k x = false

#trojan_contract PVNP.WellPosed.P_ne_NP_iff_forall_exists_nat :
  PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM ↔ ∀ a : ℕ, ∃ b : ℕ, PVNP.WellPosed.Rnat a b = false

#trojan_contract PVNP.WellPosed.hierDiag_not_mem_P_TM :
  PVNP.WellPosed.hierDiag ∉ PVNP.Discrete.P_TM

#trojan_contract PVNP.WellPosed.hierDiag_not_decided_within :
  ∀ (M : PVNP.Discrete.TM) (T : ℕ → ℕ) (N : ℕ),
    (∀ n, N ≤ n → T n ≤ (n + 2) ^ n) → ¬ M.Decides PVNP.WellPosed.hierDiag T

#trojan_contract PVNP.Discrete.P_TM_subset_NP_TM : PVNP.Discrete.P_TM ⊆ PVNP.Discrete.NP_TM

/-! ### I-2, I-16, I-32 (Phase XXXIV) -/

#trojan_contract PVNP.InterferenceOrder.sat_chain_iff_sgn :
  ∀ (m : ℕ) (x : Fin m → Bool),
    (∃ a : ℕ → Bool, PVNP.PartI.evalFormula a (PVNP.InterferenceOrder.chain m x) = true) ↔
      (∏ i : Fin m, if x i then (-1 : ℝ) else 1) = 1

#trojan_contract PVNP.InterferenceOrder.chain_no_threshold :
  ∀ {m k : ℕ}, k < m → ∀ {R : PVNP.PartI.Formula → ℝ},
    (∃ L : List (Finset (Fin m) × ((Fin m → Bool) → ℝ)),
      (∀ p ∈ L, p.1.card ≤ k ∧
        ∀ x y : Fin m → Bool, (∀ i ∈ p.1, x i = y i) → p.2 x = p.2 y) ∧
      ∀ x : Fin m → Bool, R (PVNP.InterferenceOrder.chain m x) = (L.map fun p => p.2 x).sum) →
    ∀ θ : ℝ, ∃ x : Fin m → Bool,
      ¬ ((∃ a : ℕ → Bool, PVNP.PartI.evalFormula a (PVNP.InterferenceOrder.chain m x) = true) ↔
        θ < R (PVNP.InterferenceOrder.chain m x))

#trojan_contract PVNP.InterferenceOrder.WaveDevice.not_decides :
  ∀ D : PVNP.InterferenceOrder.WaveDevice,
    ¬ ∀ F : PVNP.PartI.Formula,
      ((∃ a : ℕ → Bool, PVNP.PartI.evalFormula a F = true) ↔
        D.θ < MvPolynomial.eval
          (Sum.elim
            (fun j => (D.U.mulVec
              (fun i => ∑ p ∈ Finset.range F.length, D.prep p (F.getD p []) i) j).re)
            (fun j => (D.U.mulVec
              (fun i => ∑ p ∈ Finset.range F.length, D.prep p (F.getD p []) i) j).im))
          D.P)

#trojan_contract PVNP.InterferenceOrder.SAT_dense_no_threshold :
  ∀ (m : ℕ) {k : ℕ}, k < m → ∀ {g : (Fin (6 * (m + 1) ^ 2) → Bool) → ℝ},
    (∃ L : List (Finset (Fin (6 * (m + 1) ^ 2)) × ((Fin (6 * (m + 1) ^ 2) → Bool) → ℝ)),
      (∀ p ∈ L, p.1.card ≤ k ∧
        ∀ x y : Fin (6 * (m + 1) ^ 2) → Bool, (∀ i ∈ p.1, x i = y i) → p.2 x = p.2 y) ∧
      ∀ x, g x = (L.map fun p => p.2 x).sum) →
    ∀ θ : ℝ, ¬ ∀ z : Fin (6 * (m + 1) ^ 2) → Bool,
      (List.ofFn z ∈ PVNP.Discrete.SATV.SAT_dense ↔ θ < g z)

#trojan_contract PVNP.CubeInterface.sgn_eq_par :
  ∀ {n : ℕ} (x : Fin n → Bool),
    (∏ i : Fin n, if x i then (-1 : ℝ) else 1) =
      if PVNP.CubeInterface.par (List.ofFn x) then -1 else 1

#trojan_contract PVNP.CubeInterface.PARITY_mem_P_TM :
  {x : List Bool | PVNP.CubeInterface.par x = true} ∈ PVNP.Discrete.P_TM

#trojan_contract PVNP.CubeInterface.order_lower_bound_in_P :
  ∃ L ∈ PVNP.Discrete.P_TM, ∀ (n k : ℕ), k < n → ∀ g : (Fin n → Bool) → ℝ,
    (∃ Ls : List (Finset (Fin n) × ((Fin n → Bool) → ℝ)),
      (∀ p ∈ Ls, p.1.card ≤ k ∧
        ∀ x y : Fin n → Bool, (∀ i ∈ p.1, x i = y i) → p.2 x = p.2 y) ∧
      ∀ x, g x = (Ls.map fun p => p.2 x).sum) →
    ∀ θ : ℝ, ¬ ∀ z : Fin n → Bool, (List.ofFn z ∈ L ↔ θ < g z)

#trojan_contract PVNP.CubeInterface.bigInterface_not_useful :
  ¬ ∀ e : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ f : (Fin n → Bool) → Bool,
    2 ^ n ≤ (∑ i : Fin n, (Finset.univ.filter fun x : Fin n → Bool =>
      f x ≠ f (Function.update x i (!x i))).card) →
    ¬ ∃ (α : Type) (C : PVNP.Circuits.Circuit α),
      C.size ≤ n ^ e ∧ ∀ x, C.eval (PVNP.NaturalProofs.toIn x) = f x

#trojan_contract PVNP.CubeInterface.bigInterface_large :
  ∀ n : ℕ, 2 ≤ n →
    2 ^ (2 ^ n) ≤ 2 ^ (1 * n) * PVNP.NaturalProofs.count PVNP.CubeInterface.BigInterface n

#trojan_contract PVNP.CubeInterface.cubeGrowth_SAT_dense :
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N,
    c₀ * (2 : ℝ) ^ (γ * n) ≤
      (((∑ i : Fin n, (Finset.univ.filter fun x : Fin n → Bool =>
        PVNP.NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense n x ≠
          PVNP.NaturalProofs.slice PVNP.Discrete.SATV.SAT_dense n
            (Function.update x i (!x i))).card) : ℕ) : ℝ)

#trojan_contract PVNP.CubeInterface.cubeGrowth_not_separating :
  ∃ L ∈ PVNP.Discrete.P_TM, ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ N : ℕ, ∃ n ≥ N,
    c₀ * (2 : ℝ) ^ (γ * n) ≤
      (((∑ i : Fin n, (Finset.univ.filter fun x : Fin n → Bool =>
        PVNP.NaturalProofs.slice L n x ≠
          PVNP.NaturalProofs.slice L n (Function.update x i (!x i))).card) : ℕ) : ℝ)

#trojan_contract PVNP.ObligationCore.obligations_core :
  ∀ κ β γ : ℝ,
    ((PVNP.NonconstructibleFamily.npFamilyModel.NPst \
        PVNP.NonconstructibleFamily.npFamilyModel.Pst).Nonempty ↔
      ∀ (A : PVNP.Discrete.WCC) (T : ℕ → ℕ), A.Decides PVNP.Discrete.SATV.SAT_dense T →
        ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧ p.eval n < T n) ∧
    ((∀ (A : PVNP.Discrete.WCC) (T : ℕ → ℕ), A.Decides PVNP.Discrete.SATV.SAT_dense T →
        ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧ p.eval n < T n) ↔
      PVNP.Discrete.P_TM ≠ PVNP.Discrete.NP_TM) ∧
    (PVNP.ExpanderInterface.ExpanderGrowth (PVNP.ExpanderInterface.ConstDecides κ β γ)
        (fun _ _ => 1) (PVNP.ExpanderInterface.constTraj κ β γ) PVNP.Discrete.SATV.SAT_dense ↔
      ∀ (A : PVNP.Discrete.WCC) (T : ℕ → ℕ), A.Decides PVNP.Discrete.SATV.SAT_dense T →
        ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧ p.eval n < T n) ∧
    (PVNP.ExpanderInterface.ExpanderGrowth (PVNP.LockedExpanderScope.NUConstDecides κ β γ)
        (fun _ _ => 1) (PVNP.ExpanderInterface.constTraj κ β γ) PVNP.Discrete.SATV.SAT_dense ↔
      PVNP.Discrete.SATV.SAT_dense ∉ PVNP.Circuits.Ppoly) ∧
    (PVNP.ExpanderInterface.ExpanderGrowth (PVNP.LockedExpanderScope.NUConstDecides κ β γ)
        (fun _ _ => 1) (PVNP.ExpanderInterface.constTraj κ β γ) PVNP.Discrete.SATV.SAT_dense →
      ∀ (A : PVNP.Discrete.WCC) (T : ℕ → ℕ), A.Decides PVNP.Discrete.SATV.SAT_dense T →
        ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧ p.eval n < T n) ∧
    ((∀ (A : PVNP.Discrete.WCC) (T : ℕ → ℕ), A.Decides PVNP.Discrete.SATV.SAT_dense T →
        ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ n, N ≤ n ∧ p.eval n < T n) ↔
      ∀ (c : List Bool) (k : ℕ), ∃ x : List Bool, PVNP.WellPosed.R c k x = false)

/-! ## Bounded traversal

The inspector's own command `#trojan_audit` is unsuitable for a 50-root bundle on this library
for two reasons, neither of which concerns its checks.

* *Output.*  It prints every event with `IO.println`.  The elaborator captures a command's
  standard output and reports it as one message when the command ends, and formatting a message
  of tens of megabytes did not finish within 15 minutes (the process was in
  `Lean.Language.reportMessages`).  A run of `#trojan_audit auditRoots` produced no output in
  13 minutes.
* *Resources.*  It normalizes with `whnf` at transparency `.all`, which also unfolds theorem
  proofs, with no bound; under a finite `maxHeartbeats` its `try … catch` does not catch the
  heartbeat exception, which is a runtime exception in Lean 4.23, so the whole command aborts.

`#trojan_audit_bounded` below is the same breadth-first traversal with the same events, and it
calls the inspector's per-declaration checks unchanged (`inspectTheorem`, which carries the
hard rules; `inspectExpr`; `inspectPredicate`).  Three things differ:

* standard output is redirected, for the duration of the traversal, to the file named by the
  environment variable `SEMANTIC_AUDIT_LOG` (default `semantic-audit.log`), flushed after every
  declaration; progress lines go to the same path with suffix `.progress`;
* each declaration is checked in three phases, `premises` (`inspectTheorem`), `type` and
  `value` (`inspectExpr`, and `inspectPredicate` for definitions), each with a fresh budget of
  `nodeBudget` thousand heartbeats; the Meta state is restored after each phase, and a phase's
  events are buffered and written only if the phase completes;
* a phase that exhausts its budget is retried once under `retryBudget` (a `retried` event), and a
  phase that fails both attempts is recorded as an `analysis_error` event naming the phase; the
  traversal continues.  `summarize.py` counts these per root (unknown is not zero) and fails if
  the `premises` phase is unknown for a `PVNP` theorem. -/

namespace PVNPSemantic

open Lean Meta Elab Command TrojanAudit

/-- Fresh heartbeat budget per phase, in the unit of `maxHeartbeats` (thousands). -/
def nodeBudget : Nat := 20000

/-- A phase that exhausts `nodeBudget` is retried once under this budget. -/
def retryBudget : Nat := 200000

/-- Run `x` under a fresh budget of `budget` thousand heartbeats, restoring the Meta state.  Its
output is buffered and written to the current standard output only on success, so a failed
attempt leaves no partial events.  Returns `none` on success and the elapsed milliseconds on
failure. -/
def attempt (budget : Nat) (x : MetaM Unit) : MetaM (Option Nat) := do
  let t ← IO.monoMsNow
  let buffer ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let out ← IO.setStdout (IO.FS.Stream.ofBuffer buffer)
  let r ← tryFinally
    (tryCatchRuntimeEx
      (withoutModifyingState <| withCurrHeartbeats <|
        withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := budget * 1000 }) do
          x
          pure none)
      (fun _ => do pure (some ((← IO.monoMsNow) - t))))
    (IO.setStdout out)
  if r.isNone then
    out.write (← buffer.get).data
  pure r

/-- One phase of the inspector's per-declaration analysis: an attempt under `nodeBudget` and, if
it fails, one under `retryBudget`.  Returns whether the retry was needed and, if both attempts
fail, their total elapsed milliseconds. -/
def phase (x : MetaM Unit) : MetaM (Bool × Option Nat) := do
  match ← attempt nodeBudget x with
  | none => pure (false, none)
  | some ms =>
    match ← attempt retryBudget x with
    | none => pure (true, none)
    | some ms' => pure (true, some (ms + ms'))

/-- The traversal; events go to the current standard output, which the caller redirects. -/
def traverse (root : Name) (log progress : IO.FS.Handle) : MetaM Unit := do
  let env ← getEnv
  let rootInfo ← getConstInfo root
  let statement ← ppExpr rootInfo.type
  emit [("event", toJson "start"), ("root", toJson root.toString),
    ("statement", toJson (toString statement)), ("node_budget", toJson nodeBudget),
    ("retry_budget", toJson retryBudget)]
  let t0 ← IO.monoMsNow
  let mut queue := #[root]
  let mut seen : Std.HashSet Name := ({} : Std.HashSet Name).insert root
  let mut i := 0
  let mut failures := 0
  let mut retries := 0
  while i < queue.size do
    let n := queue[i]!
    i := i + 1
    match env.find? n with
    | none =>
      failures := failures + 1
      emit [("event", toJson "missing"), ("declaration", toJson n.toString)]
    | some ci =>
      let typeDeps := ci.type.getUsedConstants
      let value := ci.value? (allowOpaque := true)
      let valueDeps := match value with
        | some v => v.getUsedConstants
        | none => #[]
      let extra := metadataDeps ci
      emit [("event", toJson "node"), ("declaration", toJson n.toString),
        ("kind", toJson (kind ci)), ("unsafe", toJson ci.isUnsafe),
        ("partial", toJson ci.isPartial), ("type_dependencies", names typeDeps),
        ("value_dependencies", names valueDeps), ("metadata_dependencies", names extra)]
      for dep in typeDeps ++ valueDeps ++ extra do
        unless seen.contains dep do
          seen := seen.insert dep
          queue := queue.push dep
      if kind ci == "axiom" then finding n "axiom_dependency" "declaration"
      if ci.isUnsafe then finding n "unsafe_dependency" "declaration"
      if ci.isPartial then finding n "partial_dependency" "declaration"
      let phases : List (String × MetaM Unit) :=
        [("premises", if kind ci == "theorem" then inspectTheorem n ci else pure ()),
         ("type", inspectExpr n "type" ci.type),
         ("value", match value with
           | some v => do
             inspectExpr n "value" v
             if kind ci == "definition" || kind ci == "opaque" then inspectPredicate n ci v
           | none => pure ())]
      for (label, x) in phases do
        let (retried, failed) ← phase x
        if retried then retries := retries + 1
        if let some ms := failed then
          failures := failures + 1
          emit [("event", toJson "analysis_error"), ("declaration", toJson n.toString),
            ("phase", toJson label), ("elapsed_ms", toJson ms)]
          progress.putStrLn s!"unknown: {n} [{label}] after {ms} ms"
        else if retried then
          emit [("event", toJson "retried"), ("declaration", toJson n.toString),
            ("phase", toJson label)]
    log.flush
    if i % 2000 == 0 then
      progress.putStrLn (s!"progress: {i} of {queue.size} queued, " ++
        s!"{(← IO.monoMsNow) - t0} ms, {retries} retried, {failures} unknown")
      progress.flush
  emit [("event", toJson "end"), ("root", toJson root.toString),
    ("visited", toJson queue.size), ("retried", toJson retries),
    ("analysis_errors", toJson failures)]
  progress.putStrLn (s!"done: {queue.size} declarations, {(← IO.monoMsNow) - t0} ms, " ++
    s!"{retries} retried, {failures} unknown")

def auditBounded (root : Name) : MetaM Unit := do
  unless (← getEnv).contains root do
    throwError "Unknown audit root {root}"
  let path := (← IO.getEnv "SEMANTIC_AUDIT_LOG").getD "semantic-audit.log"
  let log ← IO.FS.Handle.mk path .write
  let progress ← IO.FS.Handle.mk (path ++ ".progress") .write
  let previous ← IO.setStdout (IO.FS.Stream.ofHandle log)
  try
    traverse root log progress
  finally
    discard <| IO.setStdout previous
    log.flush
    progress.flush

elab "#trojan_audit_bounded " target:ident : command => do
  liftTermElabM <| auditBounded target.getId

end PVNPSemantic

/-! ## Terminal roots

`auditRoots` references every terminal root, so the traversal covers the union of their
transitive closures once (one traversal per root would re-walk the shared Mathlib closure 50
times).  The node events record every type, value and metadata dependency, and `summarize.py`
recomputes the closure of each root from them and attributes every finding to the roots that
reach it. -/

def auditRoots : List (PSigma fun p : Prop => p) := [
  -- Classical core and model robustness
  ⟨_, @PVNP.Discrete.P_TM_subset_NP_TM⟩,
  ⟨_, @PVNP.Discrete.SATV.SAT_dense_mem_NP_TM⟩,
  ⟨_, @PVNP.Discrete.SATV.encDense_mem_SAT_iff⟩,
  ⟨_, @PVNP.CookLevin.Gen.SAT_mem_P_TM_iff⟩,
  ⟨_, @PVNP.CookLevin.Gen.satLowerBound_iff_P_ne_NP⟩,
  ⟨_, @PVNP.SATDecideNative.P_ne_NP_iff_no_SAT_search⟩,
  ⟨_, @PVNP.MultiTape.P_multi_eq_P_TM⟩,
  ⟨_, @PVNP.Discrete.P_WCC_eq_P_TM⟩,
  ⟨_, @PVNP.Discrete.P_TM_eq_tables⟩,
  -- Well-posedness and the diagonal (this phase)
  ⟨_, @PVNP.WellPosed.P_ne_NP_iff_forall_exists⟩,
  ⟨_, @PVNP.WellPosed.P_ne_NP_iff_forall_exists_nat⟩,
  ⟨_, @PVNP.WellPosed.hierDiag_not_decided_within⟩,
  ⟨_, @PVNP.WellPosed.hierDiag_not_mem_P_TM⟩,
  ⟨_, @PVNP.PhysicalAudit.diagonal_not_mem_P_TM⟩,
  -- Manuscript readings of I-2, I-16, I-32
  ⟨_, @PVNP.PublishedWCCDepth.published_conj93⟩,
  ⟨_, @PVNP.PublishedWCCDepth.published_conj93_equivalence_iff⟩,
  ⟨_, @PVNP.LockedExpanderScope.expanderGrowthNU_SAT_iff⟩,
  ⟨_, @PVNP.LockedExpanderScope.theoremL14_transfer⟩,
  ⟨_, @PVNP.StationaryWitness.stationaryGrowth_iff.{0}⟩,
  ⟨_, @PVNP.InvariantRegression.circuitComplexity_program_iff⟩,
  ⟨_, @PVNP.InvariantRegression.program_transfer_admissible⟩,
  -- Physical model: evaluator, embedding, detector transfer
  ⟨_, @PVNP.Discrete.SweepReg.Ev.restricted_subset_P_TM⟩,
  ⟨_, @PVNP.Discrete.SweepReg.Ev.restricted_ssubset_P_TM⟩,
  ⟨_, @PVNP.PhysicalTMEmbedding.P_ctrl_eq_P_TM⟩,
  ⟨_, @PVNP.DetectorPDE.pde_detector_dynamic⟩,
  ⟨_, @PVNP.DetectorPDE.pde_detector_poly⟩,
  -- Barrier cores
  ⟨_, @PVNP.Relativization.relativization_barrier⟩,
  ⟨_, @PVNP.NaturalProofs.no_natural_SAT_proof⟩,
  ⟨_, @PVNP.Algebrization.no_algebraic_OR⟩,
  -- I-2: interaction order of clause-superposition readouts (Phase XXXIV)
  ⟨_, @PVNP.InterferenceOrder.not_threshold.{0}⟩,
  ⟨_, @PVNP.InterferenceOrder.sat_chain_iff_sgn⟩,
  ⟨_, @PVNP.InterferenceOrder.chain_no_threshold⟩,
  ⟨_, @PVNP.InterferenceOrder.WaveDevice.not_decides⟩,
  ⟨_, @PVNP.InterferenceOrder.WaveDevice.quadratic_fails⟩,
  ⟨_, @PVNP.InterferenceOrder.chainDevice_decides⟩,
  ⟨_, @PVNP.InterferenceOrder.NonlinearDevice.fails⟩,
  ⟨_, @PVNP.InterferenceOrder.SAT_dense_no_threshold⟩,
  -- I-2 and I-32 invariants against the natural-proofs criteria (Phase XXXIV)
  ⟨_, @PVNP.CubeInterface.PARITY_mem_P_TM⟩,
  ⟨_, @PVNP.CubeInterface.PARITY_no_threshold⟩,
  ⟨_, @PVNP.CubeInterface.orderAtLeast_not_useful⟩,
  ⟨_, @PVNP.CubeInterface.order_lower_bound_in_P⟩,
  ⟨_, @PVNP.CubeInterface.PARITY_interface⟩,
  ⟨_, @PVNP.CubeInterface.directed_add_twist⟩,
  ⟨_, @PVNP.CubeInterface.bigInterface_large⟩,
  ⟨_, @PVNP.CubeInterface.bigInterface_not_useful⟩,
  ⟨_, @PVNP.CubeInterface.cubeGrowth_SAT_dense⟩,
  ⟨_, @PVNP.CubeInterface.cubeGrowth_not_separating⟩,
  -- I-2, I-16, I-32: exact relationship (Phase XXXIV)
  ⟨_, @PVNP.ObligationCore.obligations_core⟩,
  ⟨_, @PVNP.NonconstructibleFamily.npFamily_iff_wccDepth⟩,
  ⟨_, @PVNP.ExpanderInterface.expanderGrowth_SAT_iff⟩
  ]

#trojan_audit_bounded auditRoots
