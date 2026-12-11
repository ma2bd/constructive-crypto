import VersoManual
import ConstructiveReductions.Semantics.Game
import ConstructiveReductions.Semantics.ObsClose
import ConstructiveReductions.Semantics.UntilBad
import ConstructiveReductions.Semantics.HCoeff
import ConstructiveReductions.Semantics.Counting

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Games Observational Closeness and Until-Bad" =>

%%%
shortTitle := "Semantics & ObsClose"
%%%

The Semantics Layer defines cryptographic security games (`IndGame` and `WinGame`), exact signed/unsigned
distinguishing advantages, quantitative observational closeness (`ObsClose`), deterministic and
probabilistic state-abstraction lemmas, quantitative statistical couplings, the Fundamental
Lemma of Game-Playing (`UntilBadSpec` / `BadEventCoupling`), and Patarin's H-Coefficients
transcript-ratio method (`HCoeffSpec` / `obsClose_of_hCoeff`).

# Indistinguishability and Winning Games

Defined in [`ConstructiveReductions/Semantics/Game.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Semantics/Game.lean).

`IndGame O` pairs a left and right `OracleImpl O`; `WinGame O Out` pairs an `OracleImpl O` with a
decidable winning predicate `win : Out → impl.stateType → Bool` (capturing EUF-CMA, collision
resistance of fixed unkeyed hashes, and general search games).

{docstring IndGame}

{docstring WinGame}

{docstring signedAdvantage}

{docstring unsignedAdvantage}

{docstring winProbability}

{docstring reductionFamilyWeightedAdvantage}

{docstring winReductionFamilyWeightedProbability}

# Quantitative Closeness and Abstractions

Defined in [`ConstructiveReductions/Semantics/ObsClose.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Semantics/ObsClose.lean).

`ObsClose o₁ o₂ q_b δ` asserts that every `q_b`-query distinguisher has unsigned advantage at most
`δ` between `o₁` and `o₂`. Observational equivalence (`ObsEq`, `ObsEqBounded`) is the special case
`δ = 0`. Three proof techniques establish `ObsClose`:

* Deterministic state abstraction (`CorrectAbstraction` → `obsEq_of_correctAbstraction`),
* Probabilistic state abstraction (`CorrectAbstractionBind` → `obsEq_of_correctAbstractionBind`),
* Query-bounded state abstraction (`CorrectAbstractionBounded` → `obsEqBounded_of_correctAbstractionBounded`),
* Uniform and unbounded-query statistical coupling (`StatisticalCoupling` → `obsClose_of_statisticalCoupling`, `obsClose_top_of_statisticalCoupling`),
* Step-indexed statistical coupling for tight birthday bounds (`IndexedStatisticalCoupling` → `obsClose_of_indexedStatisticalCoupling`).

{docstring ObsClose}

{docstring ObsEqBounded}

{docstring ObsEq}

{docstring CorrectAbstraction}

{docstring obsEq_of_correctAbstraction}

{docstring CorrectAbstractionBind}

{docstring obsEq_of_correctAbstractionBind}

{docstring CorrectAbstractionBounded}

{docstring obsEqBounded_of_correctAbstractionBounded}

{docstring StatisticalCoupling}

{docstring obsClose_of_statisticalCoupling}

{docstring obsClose_top_of_statisticalCoupling}

{docstring IndexedStatisticalCoupling}

{docstring obsClose_of_indexedStatisticalCoupling}

# Identical-Until-Bad and Fundamental Lemma

Defined in [`ConstructiveReductions/Semantics/UntilBad.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Semantics/UntilBad.lean).

When two games agree identically until a bad event triggers (as in Encrypt-then-MAC IND-CCA where
the decryption oracle rejects forged ciphertexts unless the adversary breaks MAC unforgeability),
`BadEventCoupling` proves the Fundamental Lemma of Game-Playing (`BadEventCoupling.fundamental`) and
packages it as an `UntilBadSpec` ready for `IndProof.untilBad`!

{docstring UntilBadSpec}

{docstring BadEventCoupling}

{docstring BadEventCoupling.fundamental}

{docstring untilBadSpec_of_coupling}

# Patarin H-Coefficients Lemma

Defined in [`ConstructiveReductions/Semantics/HCoeff.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Semantics/HCoeff.lean).

Patarin's H-Coefficients technique bounds the distinguishing advantage between `oReal` and `oIdeal`
purely by analyzing query-answer transcripts `τ : Transcript O`. `runTranscript` records the exact
joint distribution over `(output, transcript)` for any (possibly randomized) adversary `D`, and
`prob_runTranscript_eq` factors it cleanly into an oracle-independent adversary factor
`advTranscriptProb` times an adversary-independent interpolation probability `interpProb`. Given
an `HCoeffSpec` bounding the ideal-world bad-transcript probability (`epsBad`) and the good-transcript
interpolation ratio deficit (`epsRatio`), `obsClose_of_hCoeff` yields
`ObsClose oReal oIdeal (.ofNat q) (epsBad + epsRatio)`.

{docstring Transcript}

{docstring runTranscript}

{docstring advTranscriptProb}

{docstring interpProb}

{docstring prob_runTranscript_eq}

{docstring HCoeffSpec}

{docstring obsClose_of_hCoeff}

# Finite Counting, Uniform Sampling, and Birthday Sums

Defined in [`ConstructiveReductions/Semantics/Counting.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Semantics/Counting.lean).

Reusable finite-probability and combinatorial lemmas shared across `StatisticalCoupling`,
`IndexedStatisticalCoupling`, and `HCoeffSpec` proofs: point-mass probabilities and list-collision
union bounds for arbitrary `ComputableSample` carriers and `BitVec n`, one-time-pad XOR invariance,
duplicate detection (`hasDup`), and exact rational birthday-sum identities (`sumRat_birthday`).

{docstring Dist.expect_const_mul}

{docstring Dist.expect_le_const}

{docstring ComputableSample.uniformDist_eq_prob}

{docstring ComputableSample.uniformDist_mem_le}

{docstring Dist.uniformBitVec_eq_prob}

{docstring Dist.uniformBitVec_mem_le}

{docstring Dist.uniformBitVec_xor_left}

{docstring Dist.uniformBitVec_xor_right}

{docstring hasDup}

{docstring sumRat_birthday}
