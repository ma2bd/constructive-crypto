import VersoManual
import ConstructiveReductions.Tactic.GameHopping
import ConstructiveReductions.Tactic.Automation

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Proof Automation, Game-Hopping Tactics, and Constructivity Auditing" =>

%%%
shortTitle := "Tactics & Audit"
%%%

The Tactics Layer provides Hopscotch-parity game-hopping proof automation, specialized normalization
and soundness-extraction `simp` sets, statistical coupling and H-Coefficients dispatchers, one-line
memory and cost certification tactics, and compile-time plus whole-repository constructivity auditing.

# Normalization Simp Sets and Soundness Extraction

Defined in [`ConstructiveReductions/Tactic/SimpAttrDefs.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/SimpAttrDefs.lean),
[`ConstructiveReductions/Tactic/SimpAttrs.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/SimpAttrs.lean), and
[`ConstructiveReductions/Tactic/Automation.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/Automation.lean).

Four registered `simp` attribute sets eliminate repetitive manual `simp only [...]` lists:

* `@[simp_dist]`: `Dist` monad laws (`pure_bind`, `bind_pure`, `bind_assoc`, `map_pure`, `map_bind`,
  `bind_map`, `map_map`, `map_const`), `BitVec` XOR uniform invariance (`uniformBitVec_xor_left`/`right`),
  and cyclic group uniform shift laws (`uniformDist_scalar`, `uniformDist_mul_left`/`right`).
* `@[simp_red]`: `OracleReduction.apply`, `evalAdversaryState_*`, `evalReduction_*`, and
  `mapSecond_apply` / `bindSecond_apply` reduction-evaluation rules.
* `@[simp_rf]`: `RFTable.lookup` simplification rules (`lookup_nil`, `lookup_cons_self`,
  `lookup_cons_ne`).
* `@[simp_sound]`: `compileInd` / `compileWin`, `IndReductionBundle`, `ReductionFamily` weighted
  advantage linearity, `OrientedReduction` / `WinReduction.ofOriented` orientation rules, and `Rat`
  zero-branch collapsing lemmas.

Three normalization tactics package these sets:

* `dist_norm [extra...] (at loc)`: normalizes `Dist` and `OracleReduction.apply` expressions (and
  closes trivial `rfl` goals).
* `rf_norm [extra...] (at loc)`: normalizes `RFTable.lookup` alongside `simp_dist` and `simp_red`.
* `soundness_simp [extra...] (at loc)`: simplifies `computationalSoundness_ind` /
  `computationalSoundness_win` conclusions down to clean advantage inequalities.

# Game-Hopping, Coupling, and H-Coefficients Tactics

Defined in [`ConstructiveReductions/Tactic/GameHopping.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/GameHopping.lean)
and [`ConstructiveReductions/Tactic/Automation.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/Automation.lean).

All proof-tree construction tactics build genuine `IndProof` terms in `Type`—never erasing
computational witness data into `Prop`:

* `obs_eq` and `obs_eq_bounded`: convert an `IndProof` goal into an `ObsEq` or `ObsEqBounded`
  subgoal (exact observational equivalence, zero statistical loss).
* `by_abstraction f` / `by_abstraction ← f`: discharge an `IndProof` goal via deterministic state
  abstraction `CorrectAbstraction`.
* `by_rand_abstraction f` / `by_rand_abstraction ← f`: discharge an `IndProof` goal via
  probabilistic state abstraction `CorrectAbstractionBind`.
* `obs_eq_by_abstraction` / `obs_eq_by_rand_abstraction` (forward and `←`): discharge bare `ObsEq`
  goals directly.
* `by_coupling [C]`, `by_coupling_top [C]`, `by_indexed_coupling [C]`, and `by_hcoeff [H]`:
  discharge `IndProof` or `ObsClose` goals via bounded/unbounded `StatisticalCoupling`,
  `IndexedStatisticalCoupling`, or Patarin's `HCoeffSpec` (automatically applying `IndProof.ofObsClose`
  and `ObsClose.weaken` when needed).
* `game_hopping_reduce_assumption`: searches the active `IndAssumptions` index (`Unit`, `Bool`,
  `Sum`, `Prod`) in both forward and symmetric orientations, wrapping matching assumptions in
  `IndProof.reductionTop` / `IndProof.symm` as well as parallel framing (`IndProof.frameRight` /
  `IndProof.frameLeft`) on `parOracle` goals.
* `game_hopping_basic [G₁, ..., Gₙ]`, `game_hopping [G₁, ..., Gₙ]`, and
  `game_hopping [G₁, ..., Gₙ] using [h₁, ..., hₖ]`: chain a sequence of intermediate hybrid games
  via `IndProof.trans`, automatically attempting `game_hopping_reduce_assumption` and matching any
  user-supplied `ObsEq` / `ObsClose` / `IndProof` hint lemmas `hᵢ` (forward or symmetric) on each hop.
* `game_hopping_until_bad ℓ r_ext`: apply constructive Identical-Until-Bad (`IndProof.untilBad`)
  against winning-game assumption `ℓ` using explicit extractor `r_ext`.

{docstring OracleReduction.QueryBound.top}

{docstring IndProof.reductionTop}

{docstring IndProof.ofObsClose}

{docstring ObsClose.weaken}

{docstring sumStepErr_birthday}

# Memory and Cost Certification Tactics

Defined in [`ConstructiveReductions/Tactic/Automation.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/Automation.lean).

* `prove_peak_mem [extra...] (with inv)`: syntax-directed `MetaM` AST walker that automatically
  discharges `OracleReduction.PeakStateLe`, `AdversaryOutputPred`, and `ReductionStateSafe` goals
  across `Comp.pure`, `Comp.bind`, `Comp.call`, and `if`/`Option` branches.
* `prove_cost_bound [extra...]`: syntax-directed `MetaM` AST walker that synthesizes exact worst-case
  `AdversaryCostLe` and `ReductionCostLe` bounds under any `ResourceAlgebra` (`Nat`, `RAMCost`,
  `ATCost`), joining across `if`/`Option`/`Bool`/`Sum` branches via `AdversaryCostLe.ite_join` /
  `ReductionCostLe.ite_join` and discharging the final `ResourceAlgebra.le` inequality automatically.

{docstring AdversaryCostLe.ite_join}

{docstring ReductionCostLe.ite_join}

# Constructivity Auditing and `def_reduction`

Implemented via `#audit_constructive` and `def_reduction` in [`ConstructiveReductions/Tactic/Automation.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/Automation.lean) and the whole-library script [`Audit.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/Audit.lean).

While Lean 4's compiler already rejects `Classical.choice` in computationally relevant positions of
non-`noncomputable` definitions, checking the full kernel axiom closure catches two subtle failure
modes: definitions that silently become `noncomputable` inside a `noncomputable section` (where
`Classical.choose` would be accepted), and helper proofs or classical `Decidable` instances leaking
`Classical.choice` into a reduction's dependency closure.

Lean 4 core's `Rat.add` and `Rat.mul` use `Classical.choice` internally for coprime proofs in
`Init.Data.Rat.Basic`. Consequently, semantic distribution calculations (`Dist`) mention
`Classical.choice`, whereas *every executable reduction program lives strictly in the syntactic
`Comp` layer and must depend on zero `Classical.choice`*.

Three complementary mechanisms enforce this invariant:

1. *`def_reduction name params : Type := body`*: declares a standalone executable reduction and
   immediately runs `#audit_constructive name` at definition time.
2. *Per-definition command (`#audit_constructive decl`)*: calls `Lean.collectAxioms` at
   elaboration time and fails compilation if `decl` depends on `Classical.choice`, `sorryAx`,
   `Lean.ofReduceBool`, or `Lean.trustCompiler`. Every case-study and showcase reduction (`*_red`)
   runs `#audit_constructive` directly in its defining module.
3. *Whole-library auditor (`lake env lean Audit.lean`)*: walks every non-internal constant in
   `ConstructiveReductions.*`, asserting zero `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`
   globally and zero `Classical.choice` across all `Comp.*`, `AdversaryComp.exec`, syntactic
   `OracleReduction.*`, `OrientedReduction.*`, `WinReduction.*`, `ReductionFamily.*`, `WinReductionFamily.*`,
   and `*_red` definitions.
