import VersoManual
import ConstructiveCrypto.Calculus.Assumptions
import ConstructiveCrypto.Calculus.ProofTree
import ConstructiveCrypto.Calculus.Compile
import ConstructiveCrypto.Calculus.Soundness

open Verso.Genre Manual
open ConstructiveCrypto

set_option pp.rawOnError true

#doc (Manual) "Constructive Proof-Tree Calculus and Soundness" =>

%%%
shortTitle := "Calculus & Soundness"
%%%

The Calculus Layer is the heart of `ConstructiveCrypto`: proof trees (`IndProof` and `WinProof`) live in
`Type` (not `Prop`) so that every derivation *compiles* directly into explicit reduction families
(`compileInd`, `compileWin`) while guaranteeing machine-checked computational soundness and
Bernstein–Lange constructive disjunction!

# Assumption Suites

Defined in [`ConstructiveCrypto/Calculus/Assumptions.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Calculus/Assumptions.lean).

A proof can depend simultaneously on a family of indistinguishability assumptions (`IndAssumptions`)
and a family of winning-game assumptions (`WinAssumptions`), composed cleanly via `oplus`.

{docstring IndAssumptions}

{docstring IndAssumptions.empty}

{docstring IndAssumptions.single}

{docstring IndAssumptions.oplus}

{docstring WinAssumptions}

{docstring WinAssumptions.empty}

{docstring WinAssumptions.single}

{docstring WinAssumptions.oplus}

# Proof Trees and Modular Substitution

Defined in [`ConstructiveCrypto/Calculus/ProofTree.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Calculus/ProofTree.lean).

`IndProof` supports:
* Quantitative observational closeness (`obsClose`, with `ofObsEq` and `ofObsEqBounded` shorthands),
* Transitivity (`trans`) and symmetry (`symm`),
* Direct assumption invocation (`assumption`),
* Wrapping a sub-proof through an `OracleReduction` (`reduction`),
* Identical-until-bad hops backed by a `WinReduction` (`untilBad`),
* Indexed hybrid families (`hybrid`) of arbitrary non-constant depth `n` (such as `q` queries or
  `κ` GGM tree levels),
* Modular proof-tree composition via `IndProof.subst` (plugging a proof of assumption `B` into a
  proof that assumes `B`—used to compose `DDH → OTUC-Pub → One-Time Secrecy → IND-CPA-Pub` and
  `PRG → Multi-Sample PRG → GGM PRF`).

`WinProof` similarly supports winning-game assumptions (`winAssumption`), winning-game reductions
(`winReduction`), and hopping across indistinguishability proofs (`hopInd`).

{docstring IndProof}

{docstring IndProof.ofObsEq}

{docstring IndProof.ofObsEqBounded}

{docstring IndProof.subst}

{docstring WinProof}

# Reduction Compilation

Defined in [`ConstructiveCrypto/Calculus/Compile.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Calculus/Compile.lean).

`compileInd` traverses an `IndProof` tree and produces an `IndReductionBundle`: a `ReductionFamily` for
every indistinguishability assumption `j`, a `WinReductionFamily` for every winning-game assumption `ℓ`,
and an exact rational statistical loss `statLoss`. Calling `indAttack` or `winAttack` extracts a
single executable attack program for any active assumption! `compileWin` performs the corresponding
compilation for `WinProof`.

{docstring IndReductionBundle}

{docstring IndReductionBundle.totalWeight}

{docstring IndReductionBundle.indAttack}

{docstring IndReductionBundle.winAttack}

{docstring compileInd}

{docstring WinReductionBundle}

{docstring compileWin}

# Soundness and Constructive Disjunction

Defined in [`ConstructiveCrypto/Calculus/Soundness.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Calculus/Soundness.lean).

Every compiled `IndReductionBundle` satisfies:
1. *Exact Signed Identity (`computationalSoundness_ind_exact`)*: the signed distinguishing
   advantage equals the sum of weighted signed assumption advantages up to winning-game bad-event
   terms and `statLoss`.
2. *Unsigned Master Bound (`computationalSoundness_ind`)*: unsigned advantage is bounded by the
   sum of unsigned assumption advantages plus winning-game probabilities plus `statLoss`.
3. *Constructive Disjunction (`constructive_disjunction_ind`)*: if `unsignedAdvantage D o₁ o₂ - statLoss`
   is strictly positive, then *either* one of the compiled indistinguishability attacks achieves
   advantage at least `(adv - statLoss) / totalWeight`, *or* one of the compiled winning-game
   attacks achieves winning probability at least `(adv - statLoss) / totalWeight`.
4. *Winning-Game Soundness (`computationalSoundness_win`)*: for any `WinProof`, the protocol
   winning probability is bounded by the compiled assumption attacks plus `statLoss`.

{docstring computationalSoundness_ind_exact}

{docstring computationalSoundness_ind}

{docstring constructive_disjunction_ind}

{docstring computationalSoundness_win}
