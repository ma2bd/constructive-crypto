import VersoManual
import ConstructiveCrypto.Leaderboard

open Verso.Genre Manual
open ConstructiveCrypto

set_option pp.rawOnError true

#doc (Manual) "Verified Constructive Proof Leaderboards" =>

%%%
shortTitle := "Proof Leaderboards"
%%%

Source: [`ConstructiveCrypto/Leaderboard.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Leaderboard.lean).

Because every constructive reduction proof in `ConstructiveCrypto` produces an explicit, executable
attack program, a concrete rational advantage bound `(w, δ)`, and a machine-checked `ResourceAlgebra`
cost bound `(initCost, stepCost)`, competing proofs of the *same* cryptographic theorem can be
objectively ranked on a *kernel-verified leaderboard*—with zero self-reported numbers and zero
possibility of hiding computation outside the cost meter.

# Challenges Submissions and Pareto Frontiers

A `SingleIndChallenge` fixes the target game, assumption, query bound `qBound`, opaque primitive
operation interface (`Op`, `evalOp`), and Bernstein–Lange `ATCost` model (`costModel`). Any
`SingleIndSubmission ch` must supply a computable `ReductionFamily` together with Lean proofs of
its advantage bound (`soundness`) and worst-case `initCost` / `stepCost` under `ch.costModel`.

From each verified submission we extract `SubmissionMetrics` across four axes—tightness weight `w`,
statistical loss `δ`, total overhead area, and total overhead time—and evaluate:

* *Strict Pareto dominance (`SubmissionMetrics.dominates`)* and the *Pareto frontier
  (`paretoFrontier`)*,
* *Bernstein–Lange Cost/Advantage Ratio (`SubmissionMetrics.blCostRatio`)*: for any concrete
  adversary profile `(advAT, advEps)`, computes `AT(R(D)) / eps_assump` where
  `eps_assump = (advEps - δ) / w` (lower is better; returns `none` when `advEps ≤ δ`).

{docstring SingleIndChallenge}

{docstring SingleIndSubmission}

{docstring SingleIndSubmission.combinedCostBound}

{docstring SubmissionMetrics}

{docstring SubmissionMetrics.dominates}

{docstring paretoFrontier}

{docstring SubmissionMetrics.blCostRatio}

{docstring renderLeaderboard}

# Feistel Leaderboard Strict Dominance

Both `feistelTightSubmission` and `feistelCoarseSubmission` share the exact same weight-3 PRF
reduction `feistel3_prf_family` (with identical `initCost = ⟨4, 4⟩` and `stepCost = ⟨10, 10⟩`
under `feistelATCostModel`), while the Bellare–Rogaway deferred-`RF₁` analysis cuts the
statistical loss by more than half. Theorem `feistelLeaderboard_tight_dominates_coarse` certifies
strict Pareto dominance for every `q ≥ 1`.

{docstring feistelChallenge}

{docstring feistelTightSubmission}

{docstring feistelCoarseSubmission}

{docstring feistelLeaderboard_tight_dominates_coarse}

# ElGamal Leaderboard Honest Opaque Ops and Pareto Frontier

To compare the compositional Hybrid ElGamal proof (`weight = 2q`, `δ = 0`) against the Tight
Random-Self-Reducibility proof (`weight = 2`, `δ = 1/|G|`) fairly, `elGamalChallenge` fixes an
opaque primitive-operation signature `GroupOpSpec G` (`GroupOpIdx.mul` and `GroupOpIdx.pow`) billed
under `groupATCostModel G` (`pow = ⟨32, 64⟩`, `mul = ⟨4, 2⟩`, `rand = ⟨2, 2⟩`, `oracle/read/write = ⟨1, 1⟩`).

Every group multiplication and exponentiation inside both `ddhHybridGroupOpStepRed` (`2 pow + 1 mul`,
`stepCost = ⟨73, 135⟩`) and `ddhTightGroupOpRed` (`4 pow + 3 mul`, `stepCost = ⟨145, 267⟩`) is
dispatched through `.call (.op ...)` and honestly metered. Because Hybrid wins on statistical loss
and per-query `ATCost` while Tight wins on tightness weight, `elGamalLeaderboard_pareto_frontier`
proves that *neither dominates the other* for any `q ≥ 2`—forming a genuine machine-checked Pareto
frontier where Hybrid wins the Bernstein–Lange score at small `q` and Tight wins at large `q`.

{docstring GroupOpIdx}

{docstring groupATCostModel}

{docstring ddhTightGroupOpCombined}

{docstring ddhHybridGroupOpCombined}

{docstring elGamalChallenge}

{docstring elGamalHybridSubmission}

{docstring elGamalTightSubmission}

{docstring elGamalLeaderboard_pareto_frontier}
