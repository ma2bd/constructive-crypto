import VersoManual
import ConstructiveReductions.Leaderboard

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Verified Constructive Proof Leaderboards" =>

%%%
shortTitle := "Proof Leaderboards"
%%%

Source: [`ConstructiveReductions/Leaderboard.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Leaderboard.lean).

Because every constructive reduction proof in `ConstructiveReductions` produces an explicit, executable
attack program, a concrete rational advantage bound `(w, δ)`, and a machine-checked `ResourceAlgebra`
cost bound `(initCost, stepCost)`, competing proofs of the *same* cryptographic theorem can be
objectively ranked on a *kernel-verified, cheat-proof leaderboard*—with zero self-reported numbers
and zero possibility of hiding computation outside the cost meter.

# Type-Enforced Parametric Challenges

A `ParametricIndChallenge` closes the `Comp.pure` cost-dodging loophole at the type level by
separating:

* *Opaque reduction context (`Ctx`)*: visible to reduction programs (`family : (ctx : ch.Ctx) → ...`),
  exposing only abstract carrier types, sizes, generators, and typed `.op` signatures (`Op ctx`),
  with *no* concrete algebraic operations (`mul`, `pow`, `F.eval`, etc.) in scope.
* *Semantic instantiation (`Inst`, with `toCtx : Inst → Ctx`)*: visible *only* to the soundness
  proof (`soundness`), supplying concrete algebraic instances (`PrimeOrderCyclicGroup G`, `PRF`)
  and the operation evaluator `evalOp inst`.

Because a `ParametricIndSubmission ch` is polymorphic over the opaque context `ctx`, Lean's type
system makes calling unbilled primitive implementations inside `Comp.pure` un-typecheckable: every
primitive operation *must* go through `.call (.op ...)` and be billed honestly under `ch.costModel`.
Instantiating a parametric submission at any concrete `inst : ch.Inst` yields a
`SingleIndSubmission` and `SubmissionMetrics` across four axes (weight `w`, statistical loss `δ`,
total overhead area, total overhead time), enabling strict Pareto dominance
(`SubmissionMetrics.dominates`), Pareto frontiers (`paretoFrontier`), and the
*Bernstein–Lange Cost/Advantage Ratio* (`SubmissionMetrics.blCostRatio`).

{docstring ParametricIndChallenge}

{docstring ParametricIndSubmission}

{docstring SingleIndChallenge}

{docstring SingleIndSubmission}

{docstring SingleIndSubmission.combinedCostBound}

{docstring SubmissionMetrics}

{docstring SubmissionMetrics.dominates}

{docstring paretoFrontier}

{docstring SubmissionMetrics.blCostRatio}

{docstring renderLeaderboard}

# Feistel Leaderboard Strict Dominance

In `feistelParamChallenge`, reduction programs receive only `PRFHandle n` (the abstract key space
and its uniform sampler—*no* `F.eval` function!), so every local round-2 and round-3 PRF call inside
`feistel3OpRed1` and `feistel3OpRed2` is forced through `PRFOpIdx.eval` and honestly metered under
`feistelATCostModel` (`initCost = ⟨4, 4⟩`, `stepCost = ⟨13, 13⟩`). Both `feistelTightParamSubmission`
and `feistelCoarseParamSubmission` share the same parametric weight-3 reduction `feistel3OpCombined`,
and `feistelLeaderboard_tight_dominates_coarse` certifies strict Pareto dominance for every `q ≥ 1`.

{docstring PRFHandle}

{docstring PRFOpIdx}

{docstring feistel3OpCombined}

{docstring feistelParamChallenge}

{docstring feistelTightParamSubmission}

{docstring feistelCoarseParamSubmission}

{docstring feistelLeaderboard_tight_dominates_coarse}

# ElGamal Leaderboard Honest Opaque Ops and Pareto Frontier

In `elGamalParamChallenge`, reduction programs receive only `GroupHandle` (the abstract carrier type
`G`, order `order`, positivity `orderPos`, and generator `gen`—*no* `FiniteCyclicGroup G`, no `mul`,
no `pow`, no `inv`, and no `log` in scope!). Every group multiplication and exponentiation inside
both `ddhHybridParamStepRed` (`2 pow + 1 mul`, `stepCost = ⟨73, 135⟩`) and `ddhTightParamRed`
(`4 pow + 3 mul`, `stepCost = ⟨145, 267⟩`) is forced by Lean's type system to dispatch through
`GroupOpIdx` and be metered under `groupATCostModel`.

Because Hybrid wins on statistical loss (`0 < 1/|G|`) and per-query `ATCost` while Tight wins on
tightness weight (`2 < 2q`), `elGamalLeaderboard_pareto_frontier` proves that *neither dominates
the other* for any `q ≥ 2`—forming a genuine machine-checked Pareto frontier where Hybrid wins the
Bernstein–Lange score at small `q` and Tight wins at large `q`.

{docstring GroupHandle}

{docstring GroupOpIdx}

{docstring groupATCostModel}

{docstring ddhTightParamCombined}

{docstring ddhHybridParamCombined}

{docstring elGamalParamChallenge}

{docstring elGamalHybridParamSubmission}

{docstring elGamalTightParamSubmission}

{docstring elGamalLeaderboard_pareto_frontier}

# Scheme-Design Challenges and Memory-Tightness Leaderboard

`ParametricSchemeChallenge` and `ParametricSchemeSubmission` extend competitive verification from
fixed-protocol proofs to *joint scheme + reduction design*: contestants submit *both* a strictly
parametric scheme program (seeing only opaque `Ctx` and metered `Op` calls) and a constructive
reduction, certified simultaneously on six objective axes (`SchemeSubmissionMetrics`):

1. `schemeOpCost`: metered per-encryption operational `ATCost` of the submitted scheme itself,
2. `bandwidth`: *type-enforced* ciphertext length (`Fin ctLen → ctx.G`, so schemes cannot misreport
   ciphertext size),
3. `weight`: tightness multiplier `W`,
4. `statLoss`: additive statistical loss `δ`,
5. `totalOverheadAT`: memory-aware Bernstein–Lange reduction overhead via `ATCost.withMemory`,
6. `peakMem`: certified peak reduction state memory in machine words via `PeakStateLeBounded`,
   measured strictly by the trusted `StateShape` universe (`StateShape.toType` / `StateShape.words`).

On `ddhPubEncSchemeChallenge`, `elGamalParamScheme` is written purely over `GroupHandle` +
`GroupOpSpec` (`schemeOpCost = ⟨70, 132⟩`, `bandwidth = 2`), and three verified submissions compete:
`ElGamal + Hybrid (2q)` (`peakMem = 1`), `ElGamal + Tight RSR (cached)` (`peakMem = 3`), and the
stateless `ElGamal + Tight RSR (0-mem)` (`ddhTightZeroMemParamCombined`, `peakMem = 0`).
`ddhSchemeLeaderboard_pareto_and_dominance` proves that for every `PrimeGroupInst` and every `q ≥ 2`,
the zero-memory tight reduction strictly dominates the cached tight reduction, leaving
`{Hybrid (2q), Tight RSR (0-mem)}` as the exact 2-point 6-axis Pareto frontier.

{docstring SchemeSubmissionMetrics}

{docstring SchemeSubmissionMetrics.dominates}

{docstring schemeParetoFrontier}

{docstring renderSchemeLeaderboard}

{docstring ParametricSchemeChallenge}

{docstring ParametricSchemeSubmission}

{docstring GroupPubEncScheme}

{docstring elGamalParamScheme}

{docstring ddhPubEncSchemeChallenge}

{docstring ddhTightZeroMemParamCombined}

{docstring elGamalHybridSchemeSubmission}

{docstring elGamalTightCachedSchemeSubmission}

{docstring elGamalTightZeroMemSchemeSubmission}

{docstring ddhSchemeLeaderboard_pareto_and_dominance}
