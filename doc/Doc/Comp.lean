import VersoManual
import ConstructiveReductions.Comp.ENat
import ConstructiveReductions.Comp.Dist
import ConstructiveReductions.Comp.Comp
import ConstructiveReductions.Comp.Rand
import ConstructiveReductions.Comp.OracleImpl
import ConstructiveReductions.Comp.Reduction
import ConstructiveReductions.Comp.ReductionFamily

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Computable Programs and Reductions" =>

%%%
shortTitle := "Comp & Reductions"
%%%

The Computation Layer defines the core executable language of adversaries and reductions alongside its exact
finite rational distribution semantics. Keeping the syntactic program layer (`Comp`, `AdversaryComp`,
`ReductionComp`, `OracleReduction`, `WinReduction`, `ReductionFamily`) strictly free of semantic distributions
ensures that every extracted attack program compiles and executes without `Classical.choice`.

# Extended Natural Numbers

Defined in [`ConstructiveReductions/Comp/ENat.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/ENat.lean).

Query bounds range over `ENat` (`ofNat n` for bounded-query reductions and `top` for unbounded
query complexity), supporting addition, order, and monotonicity.

{docstring ENat}

# Exact Finite Rational Distributions

Defined in [`ConstructiveReductions/Comp/Dist.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/Dist.lean).

`Dist α` represents a finite discrete probability distribution over `α` with exact rational weights
(`Rat`), normalized so that all weights are non-negative and sum to `1`. No Mathlib measure theory
or real analysis is required: every probability and advantage is an exact computable `Rat`.

{docstring Dist}

{docstring Dist.pure}

{docstring Dist.bind}

{docstring Dist.map}

{docstring Dist.expect}

{docstring Dist.probBool}

{docstring Dist.probEvent}

{docstring Dist.uniformFin}

{docstring Dist.uniformBitVec}

# Free Oracle Computation Monad

Defined in [`ConstructiveReductions/Comp/Comp.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/Comp.lean).

`Comp O α` is the free monad over an oracle interface `O : OracleSpec I`. Every program is a finite
decision tree whose leaves return outputs and whose internal nodes make oracle calls with typed
continuations.

{docstring OracleSpec}

{docstring Comp}

{docstring Comp.bind}

{docstring Comp.simulate}

{docstring Comp.QueryLe}

# Explicit Finite Randomness

Defined in [`ConstructiveReductions/Comp/Rand.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/Rand.lean).

All randomness in executable adversaries and reductions goes through `RandOp.uniformFin`, which has
both an exact semantic interpretation (`RandSpec.toDist`) and a runnable `StdGen` sampler
(`RandSpec.toStdGen`). Any finite type equipped with `ComputableSample α` (bijection with
`Fin card`) can be sampled uniformly in both worlds.

{docstring RandOp}

{docstring RandSpec}

{docstring RandSpec.toDist}

{docstring RandSpec.toStdGen}

{docstring ComputableSample}

{docstring ComputableSample.uniformDist}

# Oracles Adversaries and Runtime Execution

Defined in [`ConstructiveReductions/Comp/OracleImpl.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/OracleImpl.lean).

An `OracleImpl O` pairs a state type, an initial distribution, and a stateful probabilistic query
handler in `RandState`. Adversaries (`AdversaryComp Op O Out`) interact with three effect families: oracle
queries, explicit finite randomness, and typed primitive operations `Op`. Reduction handlers
(`ReductionComp Op O S Out`) additionally carry local reduction state `S`.

{docstring OracleImpl}

{docstring OpEval}

{docstring AdversaryEffect}

{docstring AdversaryComp}

{docstring AdversaryQueryLe}

{docstring AdversaryComp.runWithState}

{docstring AdversaryComp.run}

{docstring AdversaryComp.exec}

{docstring ReductionEffect}

{docstring ReductionComp}

# Stateful Oracle Reductions and Dual Action

Defined in [`ConstructiveReductions/Comp/Reduction.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/Reduction.lean).

An `OracleReduction Op O₁ O₂` acts dually:
* *Semantically on oracles* (`OracleReduction.apply`): transforms an inner oracle `o : OracleImpl O₁`
  into an outer oracle `OracleImpl O₂`.
* *Syntactically on adversaries* (`OracleReduction.applyToAdversary`): transforms an outer adversary
  `A : AdversaryComp Op O₂ Out` into an inner adversary `AdversaryComp Op O₁ Out`.

The dual action theorem `OracleReduction.goodDoubleAction` proves that both views produce the exact
same output distribution. `OrientedReduction` adds an optional bit-flip for symmetric
indistinguishability hops, and `WinReduction` adds a computable `finalize` post-processor for
winning/search games and combined hybrid reductions.

{docstring OracleReduction}

{docstring OracleReduction.apply}

{docstring OracleReduction.applyToAdversary}

{docstring OracleReduction.compose}

{docstring OracleReduction.goodDoubleAction}

{docstring OracleReduction.goodDoubleAction_withState}

{docstring OrientedReduction}

{docstring WinReduction}

{docstring WinReduction.applyToAdversary}

# Reduction Families and Hybrid Combination

Defined in [`ConstructiveReductions/Comp/ReductionFamily.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Comp/ReductionFamily.lean).

A `ReductionFamily Op O₁ O₂` is a finite indexed family of `OrientedReduction`s compiled from a
multi-step hybrid proof tree. Calling `ReductionFamily.combine` yields a *single* computable
`WinReduction` that samples a branch index uniformly from `Fin f.weight` at startup and executes
that branch—preserving exact average advantage and zero-`Classical.choice` constructivity!
`WinReductionFamily` plays the analogous role for winning-game assumptions.

{docstring ReductionFamily}

{docstring ReductionFamily.weight}

{docstring ReductionFamily.select}

{docstring ReductionFamily.combine}

{docstring WinReductionFamily}

{docstring WinReductionFamily.weight}

{docstring WinReductionFamily.combine}
