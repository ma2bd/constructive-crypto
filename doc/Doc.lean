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

#doc (Manual) "ConstructiveReductions in Lean 4" =>

%%%
shortTitle := "ConstructiveReductions"
%%%

*Executable, machine-checked cryptographic security reductions in Lean 4.*

`ConstructiveReductions` is a pure Lean 4 framework (zero Mathlib, zero external solvers) for
mechanizing cryptographic security proofs in which reductions are explicit computational objects
rather than existential witnesses. Inspired by Rogaway's explicit-reduction approach
([IACR ePrint 2006/281](https://eprint.iacr.org/2006/281)) and Daniel J. Bernstein and Tanja Lange's
critique of non-uniform concrete security (Appendices B.4, B.6, and B.7 of *Non-uniform cracks in the
concrete: the power of free precomputation*, [IACR ePrint 2012/318](https://eprint.iacr.org/2012/318)) —
and engineered for full feature parity with [Hopscotch](https://github.com/ravst/Hopscotch) — the
framework compiles proof-carrying game-hopping ASTs (`IndProof` or `WinProof`) into executable,
zero-`Classical.choice` attack transformations, accompanied by machine-checked exact rational
advantage bounds and pluggable computational cost bounds.

The project aims to make the computational content of provable security explicit, auditable, and
reusable. Here, *constructive* refers to the constructiveness of security reductions, rather than
to the resource-construction paradigm of Maurer and Renner's Constructive Cryptography (although
the library also includes a composable resource and framing bridge inspired by Maurer's CC and
SSProve, documented in the Calculus and Showcases chapters).

Every Lean declaration referenced in this manual is checked at build time: rename or alter a
definition or theorem and the manual stops compiling. All signatures and descriptions below are
pulled live from the source via `{docstring}`.

# Architectural Principle

To reconcile *executable constructivity* (Bernstein–Lange B.4/B.7) with *ergonomic game-hopping*
(Hopscotch), `ConstructiveReductions` enforces a clean *two-tier constructivity boundary*:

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

* *Computation Layer (`ConstructiveReductions/Comp/`)*: Computable oracle computations, explicit finite
  randomness, stateful oracle reductions, choice-free hybrid reduction families, and the `Dist`
  type. (All syntactic reduction definitions here live in the zero-`Classical.choice` Executable
  Reduction Tier.)
* *Semantics Layer (`ConstructiveReductions/Semantics/`)*: Indistinguishability and winning games, exact
  rational advantages, quantitative observational closeness (`ObsClose`), state abstractions,
  statistical couplings, Identical-Until-Bad, and Patarin's H-Coefficients lemma (`HCoeff`).
* *Calculus Layer (`ConstructiveReductions/Calculus/`)*: Proof-carrying game-hopping trees (`IndProof`,
  `WinProof`), modular substitution (`IndProof.subst`), reduction compilers (`compileInd`,
  `compileWin`), computational soundness, and constructive disjunction.
* *Cost Layer (`ConstructiveReductions/Cost/`)*: Pluggable `ResourceAlgebra` cost models (Appendix B.6:
  query count, `RAMCost`, `ATCost`), memory-tightness (`StateFootprint`, `PeakStateLe`,
  `PeakStateLeBounded`, `ATCost.withMemory`), and randomized `Printer` lifting (Appendix B.4).
* *Tactics Layer (`ConstructiveReductions/Tactic/`)*: Game-hopping proof tactics (`game_hopping`,
  `by_abstraction`, `by_rand_abstraction`, `game_hopping_until_bad`) and constructivity auditing
  (`#audit_constructive` and `Audit.lean`).

# Straight-Line Reductions and Non-Restartable Attackers

Classical reductions that freely *restart* or *rewind* an adversary (for Forking Lemmas, advantage
amplification, or bias-sign estimation) fail when attackers are *non-restartable, stateful, or
one-shot*—most notably post-quantum attackers holding uncloneable quantum auxiliary inputs, as
analyzed by Bitansky, Brakerski, and Kalai in
[Constructive Post-Quantum Reductions](https://arxiv.org/abs/2203.02314) (arXiv:2203.02314,
CRYPTO 2022)—or when reductions implicitly assume *predictable* attacker parameters such as a known
advantage `ε` or bias polarity.

Every reduction currently expressible in `ConstructiveReductions` satisfies two strong properties by
construction:

* *Strictly single-invocation (straight-line / one-shot)*: `OracleReduction.liftAdversary` runs
  the adversary linearly *exactly once* (no snapshotting, rewinding, or restarting).
  `ReductionFamily.combine` samples a single branch index `idx ← uniformFin w` up front and runs
  the adversary *once*, and B.4 `Printer` lifting runs the printer once and the printed attacker
  once. All proofs in the library therefore hold automatically against non-restartable, stateful,
  one-shot attackers—and preserve quantum auxiliary states under classical oracle queries with zero
  cloning or state-repair overhead.
* *No dependence on knowing `ε` or bias sign*: reductions never inspect or require `ε` to choose
  repetition counts and never restart an adversary to estimate whether `Pr[A^real = 1] > Pr[A^ideal = 1]`;
  exact signed-advantage linearity of `ReductionFamily.combine` transfers unsigned distinguishing
  advantage in a single run.

Three explicit scope boundaries apply:

* *Multi-assumption disjunctions*: when a proof (such as `Encrypt-then-MAC` or `Hash-then-PRF MAC`)
  compiles to separate single-shot reductions `R₁(A)` and `R₂(A)`, a single physical copy of a
  non-restartable state cannot execute both simultaneously; choosing one randomly adds a factor-of-2
  loss.
* *Future rewinding or multi-invocation extensions*: `OracleReduction` intentionally cannot express
  rewinding today. Future extensions may allow rewinding or multi-invocation reductions (for
  example, Forking Lemmas for Schnorr-like signatures), in which case the requirement that the
  attacker is restartable/clonable (along with its invocation bound `k > 1`) will be stated
  *explicitly in the security theorem* and tracked as an explicit type-level property and Pareto
  axis on verified leaderboards.
* *Quantum-advice vs. superposition queries (QROM)*: single-invocation straight-line reductions
  cover quantum auxiliary inputs under classical oracle access, whereas quantum superposition queries
  (QROM) require quantum oracle semantics beyond classical `Comp`.

# Comparison with Hopscotch

`ConstructiveReductions` preserves the core [Hopscotch](https://github.com/ravst/Hopscotch)
game-hopping workflow (`OracleImpl`, `OracleReduction`, `goodDoubleAction`, `game_hopping`,
`by_abstraction`, `by_rand_abstraction`, and multi-step hybrid proofs), while changing the
foundation to support constructive, executable reductions.

Where `ConstructiveReductions` goes further:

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

# Composability and Comparison with CryptHOL SSProve and UC

## Key Exchange Readiness

`ConstructiveReductions` already supports standard game-based key-exchange models: passive DH and KEM
games (`IND-CPA` / `IND-CCA` in the ROM via `ROM.lean` and `MultiUser.lean`) as well as active
Authenticated Key Exchange (Bellare–Rogaway, CK, and eCK), where a single stateful `OracleImpl`
models the active network environment (`newSession`, `send`, `revealKey`, `corrupt`, `revealState`,
`test` gated by a computable `fresh` predicate) alongside `WinGame` signature assumptions
(`EUF-CMA`) and `BadEventCoupling`. (Proving Schnorr-like signatures from DL via the Forking Lemma
would require a future explicit rewinding extension; assuming `EUF-CMA` works straight-line today.)

## Maurer Constructive Cryptography CryptHOL SSProve and Canetti UC

Modern formal cryptography approaches composability along two main tracks:

* *Canetti Universal Composability (UC)*: models interactive Turing machines (ITMs), dynamic
  PID/SID spawning, asynchronous scheduling, and asymptotic PPT runtime envelopes. While necessary
  for arbitrary concurrent MPC, threshold protocols, and global setups (GUC), its scheduling and
  asymptotic machinery conflicts with tight, concrete Bernstein–Lange bounds (`ATCost`, memory
  tightness) and is rarely used for real-world proofs of TLS 1.3, Signal, Noise, or KEMs.
* *Maurer Constructive Cryptography (CryptHOL) and SSProve (State-Separating Proofs)*: both target
  *concrete security* and *algebraic composition* of stateful oracle systems, and map almost
  one-to-one onto `ConstructiveReductions`'s existing abstractions:
  * CC *Resource* (`R`) / SSProve *Closed Package* (`∅ → E`) corresponds to `OracleImpl O`, which
    already owns a private `stateType` (state-separating by construction).
  * CC *Converter / Simulator* (`π`, `σ`) / SSProve *Open Package* (`I → E`) corresponds to
    `OracleReduction Op O₁ O₂`.
  * CC *Attachment* (`π R`) / SSProve *Sequential Wiring* (`P ∘ Q`) corresponds to
    `r.apply evalOp o` (`r ◇ o`) and `OracleReduction.rcompose`.
  * CC *Sequential Composition* / SSProve *Sequential Framing* corresponds to `IndProof.reduction`,
    `IndProof.subst`, and `Constructs.composeSeq`.
  * CC *Concrete Construction & Indistinguishability* (`R ──(π, σ)──► S`) corresponds to `ObsClose`,
    `IndProof`, and `Constructs` (`ConstructiveReductions/Calculus/Composition.lean`).
  * CC *Parallel Product* (`R₁ ‖ R₂`) / SSProve *Parallel Framing* (`P ‖ Q`) is implemented directly
    via `parOracle`, `ComputableOracleImpl`, `OracleReduction.frameRight` / `frameLeft` / `parLeft` /
    `parRight` / `par`, `IndProof.frameRight` / `frameLeft` / `par`, and `Constructs.frameRight` /
    `frameLeft`, showcased end-to-end on DH Key Exchange + OTP → Secure Channel (`CCSecureChannel.lean`).

Where `ConstructiveReductions` goes beyond both CryptHOL (noncomputable Isabelle `spmf`) and SSProve
(noncomputable Rocq `SDistr`):

* *Executable, zero-`Classical.choice` reductions and simulators*: in CC, a security proof is only
  meaningful when the simulator `σ` is efficient. Representing `σ` as an `OracleReduction` means
  both reductions and simulators are audited for zero `Classical.choice`, runnable via
  `AdversaryComp.exec`, and metered under `ATCost` and `PeakStateLe`.
* *Native `WinGame` and B.7 fixed-hash constructivity*, *Patarin's H-Coefficients (`HCoeff`)*,
  *B.4 `Printer` lifting*, and *type-enforced opaque-`Op` proof and scheme-design leaderboards*.

Scope boundary compared to full Canetti UC: like CryptHOL and SSProve, `ConstructiveReductions` drives
all oracle interfaces sequentially from a single distinguisher. This fully captures active network
attackers (the distinguisher acts as the network scheduler) for KEMs, AKE, TLS-style handshakes,
and Secure Channels, while leaving dynamic concurrent spawning of unbounded sub-protocols with
global setups (GUC / general MPC) outside its sequential oracle model.

# What the Build Enforces

Four invariants hold across every commit:

* Zero `sorry` anywhere in the codebase (`weak.warningAsError := true` is enabled in both root and
  manual builds).
* Zero Mathlib dependencies: the entire framework builds cleanly on bare Lean 4.36.0.
* `lake env lean Audit.lean` walks every declaration in `ConstructiveReductions.*` and verifies zero
  `sorryAx` / `Lean.ofReduceBool` / `Lean.trustCompiler` globally, and *zero `Classical.choice`*
  across the entire executable reduction layer (`Comp.*`, `AdversaryComp.exec`, syntactic
  `OracleReduction.*`, `OrientedReduction.*`, `WinReduction.*`, `ReductionFamily.*`, `WinReductionFamily.*`,
  and every standalone `*_red` attack program).
* `lake exe constructive_reductions_test` executes compiled reductions at runtime via `AdversaryComp.exec`
  and cross-checks exact rational advantages against the proved security bounds.

{include 0 Doc.Comp}

{include 0 Doc.Semantics}

{include 0 Doc.Calculus}

{include 0 Doc.Cost}

{include 0 Doc.Tactics}

{include 0 Doc.Examples}

{include 0 Doc.Showcases}

{include 0 Doc.Leaderboard}
