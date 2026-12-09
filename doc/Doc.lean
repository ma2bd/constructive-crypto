import VersoManual

import Doc.Comp
import Doc.Semantics
import Doc.Calculus
import Doc.Cost
import Doc.Tactics
import Doc.Examples
import Doc.Showcases
import Doc.Leaderboard

open Verso.Genre Manual

set_option pp.rawOnError true

#doc (Manual) "Constructive Reduction Proofs in Lean 4" =>

%%%
shortTitle := "ConstructiveCrypto"
%%%

`ConstructiveCrypto` is a pure Lean 4 framework (zero Mathlib, zero external solvers) for
*constructive reduction proofs in cryptography*, inspired by Daniel J. Bernstein and Tanja Lange's
recommendations in Appendices B.4, B.6, and B.7 of *Non-uniform cracks in the concrete: the power
of free precomputation* (IACR ePrint 2012/318) and engineered for full feature parity with
[Hopscotch](https://github.com/ravst/Hopscotch).

Every reduction proof from a protocol `P` to assumptions `A₁, ..., Aₙ` is a proof-carrying AST
(`IndProof` or `WinProof`) that *compiles* into explicit, computable, zero-`Classical.choice` attack
programs transforming any attack on `P` into concrete attacks on `A₁, ..., Aₙ`, together with
machine-checked exact rational advantage bounds and pluggable cost bounds.

Every Lean declaration referenced in this manual is checked at build time: rename or alter a
definition or theorem and the manual stops compiling. All signatures and descriptions below are
pulled live from the source via `{docstring}`.

# Architectural Principle

To reconcile *executable constructivity* (Bernstein–Lange B.4/B.7) with *ergonomic game-hopping*
(Hopscotch), `ConstructiveCrypto` enforces a clean *two-tier constructivity boundary*:

: Executable Reduction Tier (`Comp`, `AdversaryComp`, `ReductionComp`, `OracleReduction`, `WinReduction`, `ReductionFamily`, and every compiled `*_red`)

  Purely syntactic, computable, finitely branching programs with explicit finite randomness
  (`RandOp.uniformFin`) and explicit typed primitive operations (`Op`). Every reduction program can
  be executed directly via `AdversaryComp.exec` + `StdGen`, and depends on *zero `Classical.choice`*.

: Semantic and Proof Tier (`Dist`, `ObsClose`, `UntilBad`, `IndProof`, `WinProof`, `Soundness`, `Cost`, `Tactics`)

  Assigns exact rational finite distributions (`Dist α` over Lean 4 core `Rat`) to programs and
  oracles, proves quantitative game-hopping inequalities (`computationalSoundness_ind`,
  `constructive_disjunction_ind`, `computationalSoundness_win`), lifts single-adversary proofs to
  randomized adversary printers (`b4_lift_ind_expected_unsigned`, `b4_lift_ind_overall`), and
  tracks pluggable resource bounds (`Nat` queries, `RAMCost`, `ATCost`).

Across this boundary, the library is organized into five module layers (documented in the
first five chapters below):

* *Computation Layer (`ConstructiveCrypto/Comp/`)*: Computable oracle computations, explicit finite
  randomness, stateful oracle reductions, choice-free hybrid reduction families, and the `Dist`
  type. (All syntactic reduction definitions here live in the zero-`Classical.choice` Executable
  Reduction Tier.)
* *Semantics Layer (`ConstructiveCrypto/Semantics/`)*: Indistinguishability and winning games, exact
  rational advantages, quantitative observational closeness (`ObsClose`), state abstractions,
  statistical couplings, and Identical-Until-Bad.
* *Calculus Layer (`ConstructiveCrypto/Calculus/`)*: Proof-carrying game-hopping trees (`IndProof`,
  `WinProof`), modular substitution (`IndProof.subst`), reduction compilers (`compileInd`,
  `compileWin`), computational soundness, and constructive disjunction.
* *Cost Layer (`ConstructiveCrypto/Cost/`)*: Pluggable `ResourceAlgebra` cost models (Appendix B.6:
  query count, `RAMCost`, `ATCost`) and randomized `Printer` lifting (Appendix B.4).
* *Tactics Layer (`ConstructiveCrypto/Tactic/`)*: Game-hopping proof tactics (`game_hopping`,
  `by_abstraction`, `by_rand_abstraction`, `game_hopping_until_bad`) and constructivity auditing
  (`#audit_constructive` and `Audit.lean`).

# Comparison with Hopscotch

`ConstructiveCrypto` preserves the core [Hopscotch](https://github.com/ravst/Hopscotch)
game-hopping workflow (`OracleImpl`, `OracleReduction`, `goodDoubleAction`, `game_hopping`,
`by_abstraction`, `by_rand_abstraction`, and multi-step hybrid proofs), while changing the
foundation to support constructive, executable reductions.

Where `ConstructiveCrypto` goes further:

* *Executable, zero-`Classical.choice` reductions*: every reduction runs directly via
  `AdversaryComp.exec` and `StdGen` and is checked by `#audit_constructive` and `Audit.lean`
  (no `PMF` or `Classical.choice` inside reduction programs).
* *Zero Mathlib and fast builds*: builds from scratch on bare Lean 4.36 using exact rational
  (`Rat`) distributions and advantages instead of `ENNReal` or `ℝ`.
* *Richer game and hop calculus*: native `WinGame` (EUF-CMA and fixed unkeyed hash collision
  resistance), quantitative statistical hops (`ObsClose δ` via `StatisticalCoupling`), constructive
  Identical-Until-Bad (`IndProof.untilBad`), a single oriented reduction per assumption
  (`OrientedReduction.flip`), and end-to-end query-bounded composition (`IndProof.subst`).
* *Pluggable cost models and B.4 printer lifting*: `ResourceAlgebra` bounds (`Nat`, `RAMCost`,
  `ATCost`) and randomized adversary `Printer` lifting are proved separately from probability
  bounds.

Tradeoffs compared to Hopscotch:

* *Explicit computable sampling*: any type sampled inside a reduction needs a `ComputableSample`
  bijection with `Fin card`, whereas Hopscotch allows arbitrary noncomputable `PMF`s.
* *No built-in Mathlib algebra*: heavier algebraic primitives (such as pairings or lattices)
  require defining computable interfaces or importing Mathlib in a downstream semantic package.
* *Less specialized distribution `simp` sugar*: inner `Dist` and `RFTable` rewrites are currently
  more explicit than Hopscotch's custom `PMF` simprocs.
* *Standalone `*_red` terms for strict axiom auditing*: because Lean's `collectAxioms` traverses
  erased `Prop` fields inside `IndProof`, audited reductions are written as standalone `*_red`
  definitions linked to `compileInd`.

# What the Build Enforces

Four invariants hold across every commit:

* Zero `sorry` anywhere in the codebase (`weak.warningAsError := true` is enabled in both root and
  manual builds).
* Zero Mathlib dependencies: the entire framework builds cleanly on bare Lean 4.36.0.
* `lake env lean Audit.lean` walks every declaration in `ConstructiveCrypto.*` and verifies zero
  `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` globally, and *zero `Classical.choice`*
  across the entire executable reduction layer (`Comp.*`, `AdversaryComp.exec`, syntactic
  `OracleReduction.*`, `OrientedReduction.*`, `WinReduction.*`, `ReductionFamily.*`, `WinReductionFamily.*`,
  and every standalone `*_red` attack program).
* `lake exe constructive_crypto_test` executes compiled reductions at runtime via `AdversaryComp.exec`
  and cross-checks exact rational advantages against the proved security bounds.

{include 0 Doc.Comp}

{include 0 Doc.Semantics}

{include 0 Doc.Calculus}

{include 0 Doc.Cost}

{include 0 Doc.Tactics}

{include 0 Doc.Examples}

{include 0 Doc.Showcases}

{include 0 Doc.Leaderboard}
