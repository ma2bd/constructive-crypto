import VersoManual
import ConstructiveReductions.Calculus.Assumptions
import ConstructiveReductions.Calculus.ProofTree
import ConstructiveReductions.Calculus.Compile
import ConstructiveReductions.Calculus.Soundness
import ConstructiveReductions.Calculus.Composition

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Constructive Proof-Tree Calculus and Soundness" =>

%%%
shortTitle := "Calculus & Soundness"
%%%

The Calculus Layer is the heart of `ConstructiveReductions`: proof trees (`IndProof` and `WinProof`) live in
`Type` (not `Prop`) so that every derivation *compiles* directly into explicit reduction families
(`compileInd`, `compileWin`) while guaranteeing machine-checked computational soundness and
Bernstein–Lange constructive disjunction!

# Assumption Suites

Defined in [`ConstructiveReductions/Calculus/Assumptions.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Calculus/Assumptions.lean).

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

Defined in [`ConstructiveReductions/Calculus/ProofTree.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Calculus/ProofTree.lean).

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

Defined in [`ConstructiveReductions/Calculus/Compile.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Calculus/Compile.lean).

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

Defined in [`ConstructiveReductions/Calculus/Soundness.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Calculus/Soundness.lean).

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

# Composable Resources and Framing

Defined in [`ConstructiveReductions/Calculus/Composition.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Calculus/Composition.lean).

Bridges `ConstructiveReductions`'s game-hopping calculus to Maurer's Constructive Cryptography (CC /
CryptHOL) and State-Separating Proofs (SSProve) with zero `Classical.choice` overhead:

* *Parallel resource product (`SumSpec`, `parOracle`)*: composes two stateful `OracleImpl`
  resources with independent disjoint private states (`stateType := o₁.stateType × o₂.stateType`).
* *Executable resources (`ComputableOracleImpl`)*: encapsulates an executable resource (`Comp`
  initialization and transition programs) so sibling-resource framing runs with zero
  `Classical.choice`.
* *Zero-`Classical.choice` framing & parallel converters (`frameRight`, `frameLeft`, `parLeft`,
  `parRight`, `par`)*: all audited via `#audit_constructive` with `axioms: []`, preserving exact
  observational equivalences (`frameRight_apply_obsEq`, `parLeft_apply_parOracle_obsEq`,
  `compose_apply_obsEq`) and query bounds.
* *Algebraic proof-tree framing (`IndProof.frameRight`, `IndProof.frameLeft`, `IndProof.par`)*:
  lifts any `IndProof` into a parallel context (`R₁ ‖ C` or `C ‖ R₂`) and composes two independent
  indistinguishability proofs in parallel via a 2-step hybrid (`o₁ ‖ o₂ → o₁' ‖ o₂ → o₁' ‖ o₂'`).
* *Constructive Cryptography statement (`Constructs`)*: packages `(protocol, simulator, security)`
  witnessing `R ──(protocol, simulator)──► S`, with algebraic framing laws (`Constructs.frameRight`,
  `Constructs.frameLeft`) and sequential composition (`Constructs.composeSeq`) that *compiles*
  directly into explicit executable protocols, simulators, and assumption reductions!

{docstring SumSpec}

{docstring parOracle}

{docstring ComputableOracleImpl}

{docstring OracleReduction.frameRight}

{docstring OracleReduction.frameLeft}

{docstring OracleReduction.parLeft}

{docstring OracleReduction.parRight}

{docstring OracleReduction.par}

{docstring IndProof.frameRight}

{docstring IndProof.frameLeft}

{docstring IndProof.par}

{docstring Constructs}

{docstring Constructs.frameRight}

{docstring Constructs.frameLeft}

{docstring Constructs.composeSeq}
