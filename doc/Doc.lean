import VersoManual

import Doc.Comp
import Doc.Semantics
import Doc.Calculus
import Doc.Cost
import Doc.Tactics
import Doc.Examples
import Doc.Showcases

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
