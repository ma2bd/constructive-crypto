import VersoManual
import ConstructiveReductions.Tactic.GameHopping

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Game-Hopping Tactics and Constructivity Auditing" =>

%%%
shortTitle := "Tactics & Audit"
%%%

The Tactics Layer provides Hopscotch-parity game-hopping proof automation together with compile-time and
whole-repository constructivity auditing.

# Game-Hopping Tactics

Defined in [`ConstructiveReductions/Tactic/GameHopping.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/GameHopping.lean).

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
* `game_hopping_reduce_assumption`: searches the active `IndAssumptions` index (`Unit`, `Bool`,
  `Sum`, `Prod`) in both forward and symmetric orientations and automatically wraps the matching
  assumption in `IndProof.reduction` / `IndProof.symm`.
* `game_hopping_basic [G₁, ..., Gₙ]` and `game_hopping [G₁, ..., Gₙ]`: chain a sequence of
  intermediate hybrid games via `IndProof.trans`, automatically attempting
  `game_hopping_reduce_assumption` on each hop in `game_hopping`.
* `game_hopping_until_bad ℓ r_ext`: apply constructive Identical-Until-Bad (`IndProof.untilBad`)
  against winning-game assumption `ℓ` using explicit extractor `r_ext`.

{docstring OracleReduction.QueryBound.top}

{docstring IndProof.reductionTop}

# Constructivity Auditing

Implemented via `#audit_constructive` in [`ConstructiveReductions/Tactic/GameHopping.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Tactic/GameHopping.lean) and the whole-library script [`Audit.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/Audit.lean).

While Lean 4's compiler already rejects `Classical.choice` in computationally relevant positions of
non-`noncomputable` definitions, checking the full kernel axiom closure catches two subtle failure
modes: definitions that silently become `noncomputable` inside a `noncomputable section` (where
`Classical.choose` would be accepted), and helper proofs or classical `Decidable` instances leaking
`Classical.choice` into a reduction's dependency closure.

Lean 4 core's `Rat.add` and `Rat.mul` use `Classical.choice` internally for coprime proofs in
`Init.Data.Rat.Basic`. Consequently, semantic distribution calculations (`Dist`) mention
`Classical.choice`, whereas *every executable reduction program lives strictly in the syntactic
`Comp` layer and must depend on zero `Classical.choice`*.

Two complementary mechanisms enforce this invariant:

1. *Per-definition command (`#audit_constructive decl`)*: calls `Lean.collectAxioms` at
   elaboration time and fails compilation if `decl` depends on `Classical.choice`, `sorryAx`,
   `Lean.ofReduceBool`, or `Lean.trustCompiler`. Every case-study and showcase reduction (`*_red`)
   runs `#audit_constructive` directly in its defining module.
2. *Whole-library auditor (`lake env lean Audit.lean`)*: walks every non-internal constant in
   `ConstructiveReductions.*`, asserting zero `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler`
   globally and zero `Classical.choice` across all `Comp.*`, `AdversaryComp.exec`, syntactic
   `OracleReduction.*`, `OrientedReduction.*`, `WinReduction.*`, `ReductionFamily.*`, `WinReductionFamily.*`,
   and `*_red` definitions.
