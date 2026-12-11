import ConstructiveReductions.Tactic.SimpAttrs
import Lean

/-!
# Proof Automation Tactics & `def_reduction` (`Tactic.Automation`)

Provides high-leverage proof automation tactics and commands for `ConstructiveReductions`:
- `dist_norm` / `dist_norm [...]` — normalizes `Dist`, `OracleReduction.apply`, `evalReduction`,
  `evalAdversaryState`, and uniform-shift identities via `simp_dist` and `simp_red`.
- `rf_norm` / `rf_norm [...]` — normalizes lazy `RFTable`, `hasDup`, and `Dist` expressions via
  `simp_rf`, `simp_dist`, and `simp_red`.
- `soundness_simp` / `soundness_simp [...]` — unfolds `compileInd`, `compileWin`,
  `IndReductionBundle`, and `ReductionFamily` soundness expressions and collapses zero branches.
- `by_coupling`, `by_coupling_top`, `by_indexed_coupling`, `by_hcoeff` — applies statistical
  couplings and Patarin's H-Coefficients Lemma directly to `IndProof` or `ObsClose` goals.
- `prove_peak_mem` — syntax-directed solver for `AdversaryOutputPred`, `ReductionStateSafe`, and
  `OracleReduction.PeakStateLe` peak-memory certificates.
- `prove_cost_bound` — syntax-directed solver for `AdversaryCostLe` and `ReductionCostLe` under
  any `ResourceAlgebra` (`Nat`, `RAMCost`, `ATCost`), with automatic `join` across branches.
- `#audit_constructive` & `def_reduction` — define standalone executable reductions and
  mechanically verify zero `Classical.choice`, `sorryAx`, `ofReduceBool`, and `trustCompiler`.
-/

namespace ConstructiveReductions

/-! ### Weakening & Branch-Join Helpers for Automation -/

/-- Monotonicity of `ObsClose` in the additive statistical error bound `δ`. -/
theorem ObsClose.weaken {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} {q : ENat}
    {δ₁ δ₂ : Rat} (h : ObsClose o₁ o₂ q δ₁) (hle : δ₁ ≤ δ₂) : ObsClose o₁ o₂ q δ₂ := by
  intro OpI Op evalOp D hD
  exact Rat.le_trans (h evalOp D hD) hle

/-- Helper: `sumStepErr` of `k / den` equals `(q * (q - 1) / 2) / den`. -/
theorem sumStepErr_birthday (q : Nat) (den : Rat) :
    sumStepErr (fun k => (k : Rat) / den) q = ((q * (q - 1) / 2 : Nat) : Rat) / den := by
  have hgen : ∀ (k m : Nat),
      sumStepErrFrom (fun j => (j : Rat) / den) k m =
      sumRat ((List.range m).map fun j => ((k + j : Nat) : Rat) / den) := by
    intro k m
    induction m generalizing k with
    | zero => rfl
    | succ m' ih =>
      simp only [sumStepErrFrom, ih (k + 1)]
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, sumRat_cons, List.map_map, Function.comp_def, Nat.add_zero]
      congr 1
      apply congrArg sumRat
      apply List.map_congr_left
      intro j _
      have hadd : k + 1 + j = k + (j + 1) := by omega
      rw [hadd]
  unfold sumStepErr
  rw [hgen 0 q]
  have hzero : ((List.range q).map fun j : Nat => ((0 + j : Nat) : Rat) / den) =
      ((List.range q).map fun j : Nat => (j : Rat) / den) := by
    apply List.map_congr_left
    intro j _; simp
  rw [hzero]
  exact sumRat_birthday q den

/-- Worst-case `join` cost rule for `if` expressions in `AdversaryCostLe`. -/
theorem AdversaryCostLe.ite_join {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α : Type}
    (cond : Prop) [Decidable cond] {c₁ c₂ : R} {t e : AdversaryComp Op O α}
    (ht : AdversaryCostLe M c₁ t) (he : AdversaryCostLe M c₂ e) :
    AdversaryCostLe M (ra.join c₁ c₂) (if cond then t else e) := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte]; exact .mono ht (ra.le_join_left c₁ c₂)
  · simp only [hc, ↓reduceIte]; exact .mono he (ra.le_join_right c₁ c₂)

/-- Worst-case `join` cost rule for `Option` match in `AdversaryCostLe`. -/
theorem AdversaryCostLe.option_join {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    (opt : Option β) {c₁ c₂ : R} {t : AdversaryComp Op O α} {e : β → AdversaryComp Op O α}
    (ht : AdversaryCostLe M c₁ t) (he : ∀ x, AdversaryCostLe M c₂ (e x)) :
    AdversaryCostLe M (ra.join c₁ c₂) (match opt with | none => t | some x => e x) := by
  cases opt with
  | none   => exact .mono ht (ra.le_join_left c₁ c₂)
  | some x => exact .mono (he x) (ra.le_join_right c₁ c₂)

/-- Worst-case `join` cost rule for `if` expressions in `ReductionCostLe`. -/
theorem ReductionCostLe.ite_join {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α : Type}
    (cond : Prop) [Decidable cond] {c₁ c₂ : R} {t e : ReductionComp Op O S α}
    (ht : ReductionCostLe M c₁ t) (he : ReductionCostLe M c₂ e) :
    ReductionCostLe M (ra.join c₁ c₂) (if cond then t else e) := by
  by_cases hc : cond
  · simp only [hc, ↓reduceIte]; exact .mono ht (ra.le_join_left c₁ c₂)
  · simp only [hc, ↓reduceIte]; exact .mono he (ra.le_join_right c₁ c₂)

/-- Worst-case `join` cost rule for `Option` match in `ReductionCostLe`. -/
theorem ReductionCostLe.option_join {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    (opt : Option β) {c₁ c₂ : R} {t : ReductionComp Op O S α} {e : β → ReductionComp Op O S α}
    (ht : ReductionCostLe M c₁ t) (he : ∀ x, ReductionCostLe M c₂ (e x)) :
    ReductionCostLe M (ra.join c₁ c₂) (match opt with | none => t | some x => e x) := by
  cases opt with
  | none   => exact .mono ht (ra.le_join_left c₁ c₂)
  | some x => exact .mono (he x) (ra.le_join_right c₁ c₂)

/-- Worst-case `join` cost rule for `Bool` match in `ReductionCostLe`. -/
theorem ReductionCostLe.bool_join {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α : Type}
    (b : Bool) {c₁ c₂ : R} {t e : ReductionComp Op O S α}
    (ht : ReductionCostLe M c₁ t) (he : ReductionCostLe M c₂ e) :
    ReductionCostLe M (ra.join c₁ c₂) (match b with | false => t | true => e) := by
  cases b with
  | false => exact .mono ht (ra.le_join_left c₁ c₂)
  | true  => exact .mono he (ra.le_join_right c₁ c₂)

/-- Worst-case `join` cost rule for `Sum` match in `ReductionCostLe`. -/
theorem ReductionCostLe.sum_join {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β γ : Type}
    (x : β ⊕ γ) {c₁ c₂ : R} {fl : β → ReductionComp Op O S α} {fr : γ → ReductionComp Op O S α}
    (hl : ∀ a, ReductionCostLe M c₁ (fl a)) (hr : ∀ b, ReductionCostLe M c₂ (fr b)) :
    ReductionCostLe M (ra.join c₁ c₂) (match x with | .inl a => fl a | .inr b => fr b) := by
  cases x with
  | inl a => exact .mono (hl a) (ra.le_join_left c₁ c₂)
  | inr b => exact .mono (hr b) (ra.le_join_right c₁ c₂)

end ConstructiveReductions

open Lean Elab Tactic Meta Command
open ConstructiveReductions

/-! ### 1. Distribution, Reduction, and RFTable Normalization Tactics -/

/-- Normalize `Dist`, `OracleReduction.apply`, `evalReduction`, and `evalAdversaryState` goals
using `simp_dist` and `simp_red`, closing trivial goals with `rfl`. -/
syntax "dist_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| dist_norm) =>
      `(tactic| (
        simp only [simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def]
        try rfl))
  | `(tactic| dist_norm [$ls,*]) =>
      `(tactic| (
        simp only [simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def, $ls,*]
        try rfl))
  | `(tactic| dist_norm $loc:location) =>
      `(tactic| (
        simp only [simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def] $loc:location))
  | `(tactic| dist_norm [$ls,*] $loc:location) =>
      `(tactic| (
        simp only [simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def, $ls,*] $loc:location))

/-- Normalize lazy random-function tables (`RFTable`), `hasDup`, and `Dist` expressions via
`simp_rf`, `simp_dist`, and `simp_red`. -/
syntax "rf_norm" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| rf_norm) =>
      `(tactic| (
        simp only [simp_rf, simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def, ne_eq, not_false_eq_true]
        try rfl))
  | `(tactic| rf_norm [$ls,*]) =>
      `(tactic| (
        simp only [simp_rf, simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def, ne_eq, not_false_eq_true, $ls,*]
        try rfl))
  | `(tactic| rf_norm $loc:location) =>
      `(tactic| (
        simp only [simp_rf, simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def, ne_eq, not_false_eq_true] $loc:location))
  | `(tactic| rf_norm [$ls,*] $loc:location) =>
      `(tactic| (
        simp only [simp_rf, simp_dist, simp_red, Bool.false_eq_true, Bool.true_eq_false,
          ↓reduceIte, Function.comp_def, ne_eq, not_false_eq_true, $ls,*] $loc:location))

/-! ### 2. Soundness Extraction Tactic (`soundness_simp`) -/

/-- Simplify `compileInd` / `compileWin` / `IndReductionBundle` / `ReductionFamily` soundness
expressions, unfolding assumption bundles and collapsing zero branches. -/
syntax "soundness_simp" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (Lean.Parser.Tactic.location)? : tactic

macro_rules
  | `(tactic| soundness_simp) =>
      `(tactic| simp only [simp_sound, ↓reduceDIte, reduceCtorEq, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte])
  | `(tactic| soundness_simp [$ls,*]) =>
      `(tactic| simp only [simp_sound, ↓reduceDIte, reduceCtorEq, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, $ls,*])
  | `(tactic| soundness_simp $loc:location) =>
      `(tactic| simp only [simp_sound, ↓reduceDIte, reduceCtorEq, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte] $loc:location)
  | `(tactic| soundness_simp [$ls,*] $loc:location) =>
      `(tactic| simp only [simp_sound, ↓reduceDIte, reduceCtorEq, Bool.false_eq_true,
          Bool.true_eq_false, ↓reduceIte, $ls,*] $loc:location)

/-! ### 3. Statistical Coupling & Patarin H-Coefficients Tactics -/

/-- Discharge an `IndProof` or `ObsClose` goal via a bounded `StatisticalCoupling`. -/
syntax "by_coupling" (term)? : tactic

macro_rules
  | `(tactic| by_coupling $c:term) =>
      `(tactic| first
        | exact IndProof.ofObsClose (obsClose_of_statisticalCoupling $c _)
        | exact obsClose_of_statisticalCoupling $c _
        | (apply IndProof.ofObsClose; apply ObsClose.weaken (obsClose_of_statisticalCoupling $c _); try grind)
        | (apply ObsClose.weaken (obsClose_of_statisticalCoupling $c _); try grind))
  | `(tactic| by_coupling) =>
      `(tactic| first
        | refine IndProof.ofObsClose (obsClose_of_statisticalCoupling ?_ _)
        | refine obsClose_of_statisticalCoupling ?_ _)

/-- Discharge an unbounded (`.top`) `IndProof` or `ObsClose` goal via a zero-step-error
`StatisticalCoupling`. -/
syntax "by_coupling_top" (term)? : tactic

macro_rules
  | `(tactic| by_coupling_top $c:term) =>
      `(tactic| first
        | exact IndProof.ofObsClose (obsClose_top_of_statisticalCoupling $c (by grind))
        | exact obsClose_top_of_statisticalCoupling $c (by grind)
        | refine IndProof.ofObsClose (obsClose_top_of_statisticalCoupling $c ?_)
        | refine obsClose_top_of_statisticalCoupling $c ?_
        | (apply IndProof.ofObsClose; apply ObsClose.weaken (obsClose_top_of_statisticalCoupling $c (by grind)); try grind)
        | (apply ObsClose.weaken (obsClose_top_of_statisticalCoupling $c (by grind)); try grind))
  | `(tactic| by_coupling_top) =>
      `(tactic| first
        | refine IndProof.ofObsClose (obsClose_top_of_statisticalCoupling ?_ ?_)
        | refine obsClose_top_of_statisticalCoupling ?_ ?_)

/-- Discharge a query-bounded `IndProof` or `ObsClose` goal via an `IndexedStatisticalCoupling`. -/
syntax "by_indexed_coupling" (term)? : tactic

macro_rules
  | `(tactic| by_indexed_coupling $c:term) =>
      `(tactic| first
        | exact IndProof.ofObsClose (obsClose_of_indexedStatisticalCoupling $c _)
        | exact obsClose_of_indexedStatisticalCoupling $c _
        | (apply IndProof.ofObsClose; apply ObsClose.weaken (obsClose_of_indexedStatisticalCoupling $c _); try grind)
        | (apply ObsClose.weaken (obsClose_of_indexedStatisticalCoupling $c _); try grind))
  | `(tactic| by_indexed_coupling) =>
      `(tactic| first
        | refine IndProof.ofObsClose (obsClose_of_indexedStatisticalCoupling ?_ _)
        | refine obsClose_of_indexedStatisticalCoupling ?_ _)

/-- Discharge a query-bounded `IndProof` or `ObsClose` goal via Patarin's H-Coefficients Lemma
(`obsClose_of_hCoeff`). -/
syntax "by_hcoeff" (term)? : tactic

macro_rules
  | `(tactic| by_hcoeff $h:term) =>
      `(tactic| first
        | exact IndProof.ofObsClose (obsClose_of_hCoeff $h)
        | exact obsClose_of_hCoeff $h
        | (apply IndProof.ofObsClose; apply ObsClose.weaken (obsClose_of_hCoeff $h); try grind)
        | (apply ObsClose.weaken (obsClose_of_hCoeff $h); try grind))
  | `(tactic| by_hcoeff) =>
      `(tactic| first
        | refine IndProof.ofObsClose (obsClose_of_hCoeff ?_)
        | refine obsClose_of_hCoeff ?_)

/-! ### 4. Syntax-Directed Memory Certification (`prove_peak_mem`) -/

/-- Recursive `MetaM` AST walker for `AdversaryOutputPred` and `ReductionStateSafe` goals.
Inspects the syntactic head of the `Comp` expression (`Comp.pure`, `Comp.call`, `Comp.bind`,
`ite`/`dite`/pattern match) so it is guaranteed structurally decreasing and never loops. -/
private partial def solvePeakMemGoal : TacticM Unit := do
  evalTactic (← `(tactic| repeat intro _))
  let goal ← getMainGoal
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  let head := target.getAppFn.constName?
  let args := target.getAppArgs
  let compOpt : Option Expr :=
    if head == some ``AdversaryOutputPred && args.size > 6 then some args[6]!
    else if head == some ``ReductionStateSafe && args.size > 9 then some args[9]!
    else none
  let some compRaw := compOpt | return
  let comp ← goal.withContext do whnfCore (← instantiateMVars compRaw)
  let cHead := comp.getAppFn.constName?
  let solveSubgoals : TacticM Unit := do
    let gs ← getGoals
    let mut rem := #[]
    for g in gs do
      if !(← g.isAssigned) then
        setGoals [g]
        solvePeakMemGoal
        rem := rem ++ (← getGoals).toArray
    setGoals rem.toList
  if head == some ``AdversaryOutputPred then
    match cHead with
    | some ``Comp.pure =>
        evalTactic (← `(tactic|
          exact AdversaryOutputPred.pure (by
            first
            | assumption
            | trivial
            | (simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons,
                StateFootprint.words_cons]; omega))))
    | some ``Comp.bind =>
        evalTactic (← `(tactic| refine AdversaryOutputPred.bind (P := fun _ => True) ?_ (fun _ _ => ?_)))
        solveSubgoals
    | some ``Comp.call =>
        evalTactic (← `(tactic| refine AdversaryOutputPred.call _ _ (fun _ => ?_)))
        solveSubgoals
    | some ``ite | some ``dite =>
        evalTactic (← `(tactic| split))
        solveSubgoals
    | _ =>
        let s ← saveState
        try
          evalTactic (← `(tactic| split))
          solveSubgoals
        catch _ => restoreState s
  else if head == some ``ReductionStateSafe then
    match cHead with
    | some ``Comp.pure =>
        evalTactic (← `(tactic|
          exact ReductionStateSafe.pure _ (by
            first
            | assumption
            | trivial
            | ((try simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons,
                  StateFootprint.words_cons]); (repeat split) <;> omega))))
    | some ``Comp.bind =>
        evalTactic (← `(tactic| refine ReductionStateSafe.bind (InvMid := fun _ => True) ?_ (fun _ _ _ => ?_)))
        solveSubgoals
    | some ``Comp.call =>
        let cArgs := comp.getAppArgs
        let effOpt := if cArgs.size > 3 then some cArgs[3]! else none
        let effHead ← match effOpt with
          | some eff => goal.withContext do
              let e ← whnfCore (← instantiateMVars eff)
              pure e.getAppFn.constName?
          | none => pure none
        match effHead with
        | some ``ReductionEffect.oracle =>
            evalTactic (← `(tactic| refine ReductionStateSafe.oracle _ _ (fun _ => ?_)))
            solveSubgoals
        | some ``ReductionEffect.rand =>
            evalTactic (← `(tactic| refine ReductionStateSafe.rand _ _ (fun _ => ?_)))
            solveSubgoals
        | some ``ReductionEffect.op =>
            evalTactic (← `(tactic| refine ReductionStateSafe.op _ _ (fun _ => ?_)))
            solveSubgoals
        | some ``ReductionEffect.getState =>
            evalTactic (← `(tactic| refine ReductionStateSafe.getState _ ?_))
            solveSubgoals
        | some ``ReductionEffect.setState =>
            evalTactic (← `(tactic|
              (refine ReductionStateSafe.setState _ _ ?_ ?_
               · try simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons,
                   StateFootprint.words_cons]
                 try ((repeat split) <;> omega))))
            solveSubgoals
        | _ => return
    | some ``ite | some ``dite =>
        evalTactic (← `(tactic| split))
        solveSubgoals
    | _ =>
        let s ← saveState
        try
          evalTactic (← `(tactic| split))
          solveSubgoals
        catch _ => restoreState s

/-- Core syntax-directed step solver for `AdversaryOutputPred` and `ReductionStateSafe` goals. -/
elab "prove_peak_mem_core" : tactic => solvePeakMemGoal

/-- Syntax-directed solver for `OracleReduction.PeakStateLe`, `AdversaryOutputPred`, and
`ReductionStateSafe` peak-memory certificates. Supports optional extra definitions to unfold
(`[def₁, ...]`) and an optional custom invariant (`with Inv`). -/
syntax "prove_peak_mem" (" [" Lean.Parser.Tactic.simpLemma,* "]")? (" with " term)? : tactic

macro_rules
  | `(tactic| prove_peak_mem) =>
      `(tactic| (
        first
        | (refine { Inv := fun _ => True, inv_mem := ?_, init_inv := ?_, step_safe := ?_ }
           · intro s _
             try simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons, StateFootprint.words_cons]
             try ((repeat split) <;> omega)
           · try simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
               Comp.query, Comp.map]
             prove_peak_mem_core
           · intro q s _
             try simp only [ReductionComp.sample, ReductionComp.query, ReductionComp.op,
               ReductionComp.get, ReductionComp.set, Comp.query, Comp.map]
             prove_peak_mem_core)
        | (try simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
             ReductionComp.sample, ReductionComp.query, ReductionComp.op,
             ReductionComp.get, ReductionComp.set, Comp.query, Comp.map]
           prove_peak_mem_core)))
  | `(tactic| prove_peak_mem [$ls,*]) =>
      `(tactic| (
        first
        | (refine { Inv := fun _ => True, inv_mem := ?_, init_inv := ?_, step_safe := ?_ }
           · intro s _
             try simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons, StateFootprint.words_cons, $ls,*]
             try ((repeat split) <;> omega)
           · try simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
               Comp.query, Comp.map, $ls,*]
             prove_peak_mem_core
           · intro q s _
             try simp only [ReductionComp.sample, ReductionComp.query, ReductionComp.op,
               ReductionComp.get, ReductionComp.set, Comp.query, Comp.map, $ls,*]
             prove_peak_mem_core)
        | (try simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
             ReductionComp.sample, ReductionComp.query, ReductionComp.op,
             ReductionComp.get, ReductionComp.set, Comp.query, Comp.map, $ls,*]
           prove_peak_mem_core)))
  | `(tactic| prove_peak_mem with $inv:term) =>
      `(tactic| (
        refine { Inv := $inv, inv_mem := ?_, init_inv := ?_, step_safe := ?_ }
        · intro s hs
          try simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons, StateFootprint.words_cons] at hs ⊢
          try ((repeat split) <;> omega)
        · try simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
            Comp.query, Comp.map]
          prove_peak_mem_core
        · intro q s hs
          try simp only [ReductionComp.sample, ReductionComp.query, ReductionComp.op,
            ReductionComp.get, ReductionComp.set, Comp.query, Comp.map]
          prove_peak_mem_core))
  | `(tactic| prove_peak_mem [$ls,*] with $inv:term) =>
      `(tactic| (
        refine { Inv := $inv, inv_mem := ?_, init_inv := ?_, step_safe := ?_ }
        · intro s hs
          try simp [StateFootprint.words, StateShape.words, StateShape.words_list_cons, StateFootprint.words_cons, $ls,*] at hs ⊢
          try ((repeat split) <;> omega)
        · try simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
            Comp.query, Comp.map, $ls,*]
          prove_peak_mem_core
        · intro q s hs
          try simp only [ReductionComp.sample, ReductionComp.query, ReductionComp.op,
            ReductionComp.get, ReductionComp.set, Comp.query, Comp.map, $ls,*]
          prove_peak_mem_core))

/-! ### 5. Syntax-Directed Cost Certification (`prove_cost_bound`) -/

/-- Recursive `MetaM` AST walker that synthesizes the exact worst-case `ResourceAlgebra` cost
of a normalized `AdversaryCostLe` or `ReductionCostLe` goal (using `bind`, `call`, `pure`, and
`join` across `ite` / `Option` / `Bool` / `Sum` branches). -/
private partial def solveCostSynthGoal : TacticM Unit := do
  evalTactic (← `(tactic| repeat intro _))
  let goal ← getMainGoal
  let target ← goal.withContext do instantiateMVars (← goal.getType)
  let head := target.getAppFn.constName?
  let args := target.getAppArgs
  let compOpt : Option Expr :=
    if head == some ``AdversaryCostLe && args.size > 9 then some args[9]!
    else if head == some ``ReductionCostLe && args.size > 10 then some args[10]!
    else none
  let some compRaw := compOpt | return
  let comp0 ← goal.withContext do whnfCore (← instantiateMVars compRaw)
  let cHead0 := comp0.getAppFn.constName?
  let isKnownHead (h : Option Name) : Bool :=
    h == some ``Comp.pure || h == some ``Comp.bind || h == some ``Comp.call ||
    h == some ``ite || h == some ``Option.casesOn || h == some ``Bool.casesOn ||
    h == some ``Sum.casesOn
  let comp ← if isKnownHead cHead0 then pure comp0
    else goal.withContext do whnf comp0
  let cHead := comp.getAppFn.constName?
  let isAdv := head == some ``AdversaryCostLe
  let solveSubgoals : TacticM Unit := do
    let gs ← getGoals
    let mut rem := #[]
    for g in gs do
      if !(← g.isAssigned) then
        let gTy ← g.withContext do instantiateMVars (← g.getType)
        let gHead := gTy.getAppFn.constName?
        if gHead == some ``AdversaryCostLe || gHead == some ``ReductionCostLe || gTy.isForall then
          setGoals [g]
          solveCostSynthGoal
          rem := rem ++ (← getGoals).toArray
        else
          rem := rem.push g
    setGoals (← rem.toList.filterM fun g => return !(← g.isAssigned))
  match cHead with
  | some ``Comp.pure =>
      if isAdv then evalTactic (← `(tactic| exact AdversaryCostLe.pure _))
      else evalTactic (← `(tactic| exact ReductionCostLe.pure _))
  | some ``Comp.bind =>
      if isAdv then evalTactic (← `(tactic| apply AdversaryCostLe.bind))
      else evalTactic (← `(tactic| apply ReductionCostLe.bind))
      solveSubgoals
  | some ``Comp.call =>
      if isAdv then evalTactic (← `(tactic| apply AdversaryCostLe.call))
      else evalTactic (← `(tactic| apply ReductionCostLe.call))
      solveSubgoals
  | some ``ite =>
      if isAdv then evalTactic (← `(tactic| apply AdversaryCostLe.ite_join))
      else evalTactic (← `(tactic| apply ReductionCostLe.ite_join))
      solveSubgoals
  | some ``Option.casesOn =>
      if isAdv then evalTactic (← `(tactic| apply AdversaryCostLe.option_join))
      else evalTactic (← `(tactic| apply ReductionCostLe.option_join))
      solveSubgoals
  | some ``Bool.casesOn =>
      if !isAdv then
        evalTactic (← `(tactic| apply ReductionCostLe.bool_join))
        solveSubgoals
  | some ``Sum.casesOn =>
      if !isAdv then
        evalTactic (← `(tactic| apply ReductionCostLe.sum_join))
        solveSubgoals
  | _ => return

/-- Core exact-cost synthesis for normalized `AdversaryCostLe` / `ReductionCostLe` goals. -/
elab "prove_cost_bound_synth" : tactic => solveCostSynthGoal

/-- Syntax-directed solver for `AdversaryCostLe` and `ReductionCostLe` under any `ResourceAlgebra`
(`Nat`, `RAMCost`, `ATCost`). Synthesizes exact worst-case cost via `join` across branches and
discharges the final `ResourceAlgebra.le` inequality via `omega`. -/
syntax "prove_cost_bound" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| prove_cost_bound) =>
      `(tactic| (
        try dsimp only [ReductionFamily.select, ReductionFamily.weight]
        simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
          ReductionComp.sample, ReductionComp.query, ReductionComp.op,
          ReductionComp.get, ReductionComp.set, OracleReduction.stateless, Comp.query, Comp.map,
          ReductionFamily.select, ReductionFamily.weight, ComputableSample.card]
        first
        | (apply AdversaryCostLe.mono
           · prove_cost_bound_synth
           · simp [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero,
               ResourceAlgebra.join, CostModel.adversaryStepCost, ATCost.withMemory, Nat.max_def]
             try (constructor <;> (repeat split) <;> omega)
             try ((repeat split) <;> omega)
             try grind)
        | (apply ReductionCostLe.mono
           · prove_cost_bound_synth
           · simp [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero,
               ResourceAlgebra.join, CostModel.reductionStepCost, ATCost.withMemory, Nat.max_def]
             try (constructor <;> (repeat split) <;> omega)
             try ((repeat split) <;> omega)
             try grind)))
  | `(tactic| prove_cost_bound [$ls,*]) =>
      `(tactic| (
        try dsimp only [ReductionFamily.select, ReductionFamily.weight, $ls,*]
        simp only [AdversaryComp.sample, AdversaryComp.query, AdversaryComp.op,
          ReductionComp.sample, ReductionComp.query, ReductionComp.op,
          ReductionComp.get, ReductionComp.set, OracleReduction.stateless, Comp.query, Comp.map,
          ReductionFamily.select, ReductionFamily.weight, ComputableSample.card, $ls,*]
        first
        | (apply AdversaryCostLe.mono
           · prove_cost_bound_synth
           · simp [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero,
               ResourceAlgebra.join, CostModel.adversaryStepCost, ATCost.withMemory, Nat.max_def, $ls,*]
             try (constructor <;> (repeat split) <;> omega)
             try ((repeat split) <;> omega)
             try grind)
        | (apply ReductionCostLe.mono
           · prove_cost_bound_synth
           · simp [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero,
               ResourceAlgebra.join, CostModel.reductionStepCost, ATCost.withMemory, Nat.max_def, $ls,*]
             try (constructor <;> (repeat split) <;> omega)
             try ((repeat split) <;> omega)
             try grind)))

/-! ### 6. Constructivity Auditing (`#audit_constructive`) & `def_reduction` -/

/-- `#audit_constructive decl` inspects the axiom footprint of `decl` using `Lean.collectAxioms`
and fails if `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` appears.
Use this on every standalone extracted reduction bundle `*_red` to mechanically certify that the
compiled reduction program is 100% constructive and executable! -/
elab "#audit_constructive " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let axioms ← liftCoreM <| Lean.collectAxioms name
  let forbidden : List Name :=
    [``Classical.choice, ``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]
  let bad := axioms.toList.filter (fun ax => forbidden.contains ax)
  if !bad.isEmpty then
    throwError "Constructivity audit FAILED for `{name}`: forbidden axioms found: {bad}"
  else
    logInfo m!"Constructivity audit PASSED for `{name}` (axioms: {axioms.toList})"

/-- `def_reduction name (params...) : Type := body` defines a standalone executable reduction
and immediately audits it with `#audit_constructive name` to enforce zero `Classical.choice`
at definition time. -/
macro doc?:(docComment)? "def_reduction " id:ident sig:optDeclSig ":=" val:term : command =>
  `($[$doc?]? def $id $sig := $val
    #audit_constructive $id)
