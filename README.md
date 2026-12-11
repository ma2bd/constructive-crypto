# ConstructiveReductions

**Executable, machine-checked cryptographic security reductions in Lean 4.**

ConstructiveReductions is a pure Lean 4.36 framework (zero Mathlib, zero external solvers) for mechanizing cryptographic security proofs in which reductions are explicit computational objects rather than existential witnesses.

Inspired by Rogaway's explicit-reduction approach ([IACR ePrint 2006/281](https://eprint.iacr.org/2006/281)) and **Bernstein & Lange's critique of non-uniform concrete security ([IACR ePrint 2012/318](https://eprint.iacr.org/2012/318), Appendices B.4, B.6, and B.7)** — while achieving **full feature parity with [Hopscotch](https://github.com/ravst/Hopscotch)** — the framework compiles game-based security proofs (`IndProof` or `WinProof`) into executable, **zero-`Classical.choice`** attack transformations, accompanied by machine-checked exact rational advantage bounds and pluggable computational cost bounds.

The project aims to make the computational content of provable security explicit, auditable, and reusable.

> *Terminology note:* Here, *constructive* refers to the constructiveness of security reductions, rather than to the resource-construction paradigm of Maurer and Renner's Constructive Cryptography (though the library also includes a composable resource/framing bridge inspired by Maurer's CC and SSProve — see below).

**Read the live manual at [ma2bd.github.io/constructive-reductions](https://ma2bd.github.io/constructive-reductions/)** — a Verso manual (`doc/`) built as a sibling Lake package that pulls every declaration, signature, and docstring straight from the Lean source at build time.

---

## Quick Start

```bash
# Build the entire library and test binary (zero warnings, zero sorry)
lake build

# Run executable reduction smoke tests (AdversaryComp.exec + StdGen + exact Rat checks)
lake exe constructive_reductions_test

# Run the whole-library axiom & constructivity audit
lake env lean Audit.lean

# Build and render the interactive Verso manual
(cd doc && lake build && lake exe doc --output _out)
```

---

## Architecture

| Layer | Directory | Purpose |
|---|---|---|
| **Computation Layer** | `ConstructiveReductions/Comp/` | `ENat`, exact finite rational `Dist`, free oracle monad `Comp`, `RandOp` / `ComputableSample`, `OracleImpl`, `AdversaryComp` (+ runnable `AdversaryComp.exec`), `OracleReduction`, `OrientedReduction`, `WinReduction`, `ReductionFamily` / `WinReductionFamily` (`combine` with zero `Classical.choice`) |
| **Semantics Layer** | `ConstructiveReductions/Semantics/` | `IndGame`, `WinGame`, `signedAdvantage` / `unsignedAdvantage` / `winProbability`, quantitative `ObsClose δ`, deterministic / probabilistic / bounded state abstractions (`CorrectAbstraction`, `CorrectAbstractionBind`, `CorrectAbstractionBounded`), `StatisticalCoupling` (bounded & unbounded `.top`), `IndexedStatisticalCoupling` (tight birthday bounds), `UntilBadSpec` / `BadEventCoupling` (Fundamental Lemma), Patarin's H-Coefficients (`HCoeffSpec`, `obsClose_of_hCoeff`), reusable counting & birthday sums (`Semantics/Counting.lean`) |
| **Calculus Layer** | `ConstructiveReductions/Calculus/` | `IndAssumptions`, `WinAssumptions`, `IndProof` (with `IndProof.subst` modular composition and `IndProof.longSequence`), `WinProof`, `compileInd`, `compileWin`, `computationalSoundness_ind`, `constructive_disjunction_ind`, `computationalSoundness_win`, plus Maurer CC / SSProve composition (`SumSpec`, `parOracle`, `ComputableOracleImpl`, `frameRight`/`frameLeft`/`par`, `Constructs`, `Constructs.composeSeq`) |
| **Cost Layer** | `ConstructiveReductions/Cost/` | Pluggable `ResourceAlgebra` (`Nat`, `RAMCost`, `ATCost` with `ATCost.product_mono` & `ATCost.withMemory`), memory-tightness (`StateFootprint`, `ReductionStateSafe`, `PeakStateLe`, `PeakStateLeBounded`), `CostModel`, `oracleReduction_costBound`, `reductionFamily_combine_costBound`, B.4 `Printer` lifting (`b4_lift_ind_expected_unsigned`, `b4_lift_ind_overall`) |
| **Tactics Layer** | `ConstructiveReductions/Tactic/` & `Audit.lean` | Simp sets (`simp_dist`, `simp_red`, `simp_rf`, `simp_sound`), `dist_norm`, `rf_norm`, `soundness_simp`, `obs_eq`, `obs_eq_bounded`, `by_abstraction`, `by_rand_abstraction`, `by_coupling` / `by_coupling_top` / `by_indexed_coupling` / `by_hcoeff`, `prove_peak_mem`, `prove_cost_bound`, `game_hopping [...] using [...]` (with `frameRight`/`frameLeft` framing), `game_hopping_until_bad`, `def_reduction`, `#audit_constructive`, and whole-library `Audit.lean` |

---

## Hopscotch Feature Parity Suite (`ConstructiveReductions/Examples/Proofs/`)

All 9 Hopscotch proofs are mechanized with standalone 0-`Classical.choice` reductions verified by `#audit_constructive`:

| # | Proof Module | Compiled Reduction(s) | Weight | Axioms |
|---|---|---|---|---|
| 1 | `LengthTriplingPRGSecure.lean` | `lengthTriplingPRG_red` | $2$ | `[propext, Quot.sound]` |
| 2 | `OTUCInnerImpliesOTUCDouble.lean` | `otucDouble_red` | $1$ | `[]` |
| 3 | `IndCpaRandImpliesIndCpa.lean` | `indCpaRand_to_indCpa_red` | $2$ | `[propext, Quot.sound]` |
| 4 | `OTUCPubImpliesOneTimeSecrecy.lean` | `otucPub_to_ots_red` | $2$ | `[propext, Quot.sound]` |
| 5 | `DDHImpliesElGamalOTUCPub.lean` | `ddh_elGamal_otuc_red` | $1$ | `[]` |
| 6 | `OneTimeSecrecyImpliesIndCPAPub.lean` | `ots_to_indCpaPub_red` | $q$ | `[propext, Quot.sound]` |
| 7 | `DDHImpliesElGamalIndCPAPub.lean` | `ddh_elGamal_indCpaPub_red` (via `IndProof.subst`) | $2q$ | `[propext, Quot.sound]` |
| 8 | `EncryptThenMacIndCca.lean` | `etm_indCpa_red`, `etm_mac_red` (via `untilBad`) | $1, 2$ | `[]`, `[propext, Quot.sound]` |
| 9 | `GGMSecurePRF.lean` | `ggm_prg_red` (nested `IndProof.subst`, non-constant depth $\kappa$) | $\kappa \cdot q$ | `[propext, Quot.sound]` |

---

## Bernstein–Lange Showcases & Verified Proof Leaderboards

### Showcases (`ConstructiveReductions/Examples/Showcases/`)

- **Appendix B.7 (`HashThenPrfMac.lean`)**: Constructive EUF-CMA security of $E_k \circ H$ for a **single fixed unkeyed hash function** $H$, compiling any forger into explicit 0-`Classical.choice` PRF distinguisher `hashMac_prf_red` (`[propext]`) and concrete collision finder `hashMac_cr_red` (`[]`), with exact bound $\mathrm{adv}_{\mathrm{EUF\text{-}CMA}} \le \mathrm{adv}_{\mathrm{PRF}} + \Pr[\mathrm{CR}_H] + 1/|\mathrm{Tag}|$ and native 3-step `WinProof` packaging (`hashThenPrfMac_winProof`).
- **Appendix B.6 (`StatisticalAndCostShowcase.lean`)**: Quantitative statistical closeness (`zeroAvoidance_obsClose`, bound $q / 2^n$ via `StatisticalCoupling`) plus mechanized cost bounds for actual compiled reductions under both Bernstein–Lange's `ATCost` (`ddhToElGamalRed_atCostBound`) and `RAMCost` (`lengthTriplingPRG_ramCostBound`).
- **Appendix B.4 (`B4PrinterShowcase.lean`)**: Generic lifting of compiled ElGamal (`b4_elGamal_printer_lifting`) and Encrypt-then-MAC (`b4_etm_overall_lifting`) proofs to randomized adversary `Printer`s.
- **3-Round Luby–Rackoff Feistel (`LubyRackoffFeistel.lean` + `Defs/PRP.lean`)**: Standard-model `PRF → PRP` proof via the tight PRP/PRF Switching Lemma (`prf_prp_switching`, $\frac{q(q-1)}{2|\alpha|}$ via `IndexedStatisticalCoupling`) and Bellare–Rogaway deferred-`RF₁` `BadEventCoupling`, compiling to a weight-3 zero-`Classical.choice` PRF distinguisher (`feistel3_prf_red`) with both tight (`feistel3_prp_tight_security`) and coarse (`feistel3_prp_coarse_security`) bounds and strict dominance (`feistel3_tight_strictly_dominates_coarse`).
- **Tight Weight-2 ElGamal Random-Self-Reducibility (`ElGamalTightIndCpaPub.lean`)**: Bellare–Boldyreva–Micali constant-weight-2 reduction (`ddh_elGamal_tight_indCpaPub_red`) from multi-message ElGamal `IND-CPA-Pub` to `DDH` over any `PrimeOrderCyclicGroup G`, valid for unbounded `.top` queries with statistical loss $1/|G|$ via `obsClose_top_of_statisticalCoupling`.
- **Patarin's H-Coefficients PRF-Pad (`HCoeffPrfPad.lean` + `Semantics/HCoeff.lean`)**: Mechanizes transcript factorization (`prob_runTranscript_eq`) and Patarin's H-Coefficients Lemma (`obsClose_of_hCoeff`), showcased on randomized IV-PRF encryption $\mathrm{Enc}_k(m; r) = (r, m \oplus F_k(r))$ with zero-memory PRF reduction `prfPad_prf_red` (`PeakStateLe ... 0`) and exact tight birthday bound $\frac{q(q-1)}{2 \cdot 2^n}$ (`prfPad_indCpaRand_hCoeff_security`).
- **Programmable ROM & Multi-User Combinators (`Defs/ROM.lean` + `Defs/MultiUser.lean`)**: Reusable ROM combinators (`ROMSpec`, `romOracle`, `withROM`) showcased by Hashed ElGamal `OTUC-ROM` from `DDH` (`ddh_hashedElGamal_rom_red`, `ddh_hashedElGamal_rom_security` with ROM gap $q/|G|$), plus the generic `u`-user product combinator (`MultiUserSpec`, `multiUserOracle`, `ComputableOracleImpl`) and standalone zero-`Classical.choice` hybrid reduction (`multiUser_hybrid_red`, `singleUser_to_multiUser_security` proving $\mathrm{adv}_{\text{MU}} \le u \cdot \mathrm{adv}_{\text{SU}}$).
- **Composable CC / SSProve DH Key Exchange + OTP → Secure Channel (`Calculus/Composition.lean` + `Showcases/CCSecureChannel.lean`)**: Mechanizes Maurer's Constructive Cryptography / SSProve parallel resources (`parOracle`), zero-`Classical.choice` framing & parallel converters (`frameRight`, `frameLeft`, `parLeft`, `parRight`, `par`), `IndProof.frameRight`/`frameLeft`/`par`, and `Constructs` with algebraic framing and sequential composition (`Constructs.composeSeq`). Composes DH Key Exchange (`AuthKE ──► Key` from `DDH`) with Group OTP (`Key ‖ AuthMsg ──► Sec`, information-theoretic) algebraically into `AuthKE ‖ AuthMsg ──► Sec` (`dhSecChannel_security`), with zero-choice protocol/simulator/DDH attack (`axioms: []`) and certified `3`-word simulator memory (`dhSecChannelSimulator_peakStateLe`).

### Verified Constructive Proof & Scheme-Design Leaderboards (`ConstructiveReductions/Leaderboard.lean`)

Turns constructive proofs and joint scheme designs into **kernel-verified, type-enforced parametric** competitive benchmarks (`ParametricIndChallenge`, `ParametricIndSubmission`, `ParametricSchemeChallenge`, `ParametricSchemeSubmission`, Pareto frontiers, and Bernstein–Lange Cost/Advantage scoring `blCostRatio`). Because reduction and scheme programs only receive an opaque handle (`PRFHandle` / `GroupHandle` — with **no** `F.eval`, `mul`, `pow`, `inv`, or `log` in scope), Lean's type system makes unbilled computation inside `Comp.pure` un-typecheckable:

- **Feistel 3-Round PRP Leaderboard**: Parametric over opaque `PRFHandle n` + `PRFOpSpec` (`stepCost = ⟨13, 13⟩`, billing local round-2/3 PRF calls honestly). `feistelTightParamSubmission` strictly dominates `feistelCoarseParamSubmission` for every $q \ge 1$ (`feistelLeaderboard_tight_dominates_coarse`).
- **ElGamal Multi-Message `IND-CPA-Pub` Leaderboard**: Parametric over opaque `GroupHandle` + `GroupOpSpec G` billing every `mul` and `pow` under `groupATCostModel G`. `elGamalHybridParamSubmission` (weight $2q$, $\delta = 0$, `stepCost = ⟨73, 135⟩`) and `elGamalTightParamSubmission` (weight $2$, $\delta = 1/|G|$, `stepCost = ⟨145, 267⟩`) form a **machine-checked Pareto frontier** for every $q \ge 2$ (`elGamalLeaderboard_pareto_frontier`), where Hybrid wins the Bernstein–Lange score at small $q$ and Tight wins at large $q$.
- **6-Axis `DDH → IND-CPA-Pub` Scheme-Design & Memory-Tightness Leaderboard**: `ddhPubEncSchemeChallenge` jointly meters submitted schemes (`GroupPubEncScheme` over `GroupOpSpec`, correctness, per-encryption `schemeOpCost`, `bandwidth`) AND reductions (weight, `statLoss`, memory-aware `ATCost.withMemory`, and certified `peakMem` via `PeakStateLeBounded`). `ddhSchemeLeaderboard_pareto_and_dominance` proves that `ElGamal + Tight RSR (0-mem)` (`ddhTightZeroMemParamCombined`, `peakMem = 0`) strictly dominates `ElGamal + Tight RSR (cached)` (`peakMem = 3`), leaving `{ElGamal + Hybrid (2q), ElGamal + Tight RSR (0-mem)}` as the 2-point frontier for all $q \ge 2$. Run `lake exe constructive_reductions_test` to print all live ranked tables.

---

## Constructivity Guarantee (`Audit.lean`)

`lake env lean Audit.lean` checks every non-internal constant in `ConstructiveReductions.*`:
1. **Zero** `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` anywhere in the library.
2. **Zero `Classical.choice`** across every executable program and reduction definition (`Comp.*`, `AdversaryComp.exec`, syntactic `OracleReduction.*`, `OrientedReduction.*`, `WinReduction.*`, `ReductionFamily.*`, `WinReductionFamily.*`, and every standalone `*_red` reduction).

---

## Straight-Line Reductions & Non-Restartable / Unpredictable Attackers

Classical reductions that freely **restart** or **rewind** an adversary (for Forking Lemmas, advantage amplification, or bias-sign estimation) break down when attackers are **non-restartable / stateful / one-shot** — in particular, post-quantum attackers holding uncloneable quantum auxiliary inputs $|\psi\rangle$ as analyzed by Bitansky, Brakerski, and Kalai ([arXiv:2203.02314](https://arxiv.org/abs/2203.02314), *Constructive Post-Quantum Reductions*, CRYPTO 2022) — or when reductions implicitly assume **predictable** attacker parameters such as a known advantage $\varepsilon$ or bias polarity.

- **What `ConstructiveReductions` guarantees by construction:**
  - **Strictly single-invocation ("straight-line / one-shot"):** `OracleReduction.liftAdversary` executes the adversary linearly **exactly once** (no snapshotting, rewinding, or restarting). `ReductionFamily.combine` samples one hybrid index `idx ← uniformFin w` up front and runs the adversary **once**, and B.4 `Printer` lifting runs the printer once and the printed attacker once. Every reduction currently in the library therefore remains valid against non-restartable, stateful, one-shot attackers — and preserves quantum auxiliary states $|\psi\rangle$ under classical oracle access with zero cloning or state-repair overhead.
  - **No predictability / knowledge of $\varepsilon$ or sign:** None of our reductions take $\varepsilon$ as a parameter or restart the adversary to estimate bias polarity; exact signed-advantage linearity of `ReductionFamily.combine` transfers unsigned advantage directly in a single shot.
- **Explicit boundaries to keep in mind:**
  - **Multi-assumption disjunctions (`Encrypt-then-MAC`, `Hash-then-PRF MAC`):** A proof compiling to two separate single-shot reductions $R_1(A)$ and $R_2(A)$ cannot execute *both* on a single physical copy of a non-restartable state $|\psi\rangle$; a strictly single-copy reduction must pick one branch (e.g., via a coin flip costing a factor of 2).
  - **Future rewinding / multi-invocation extensions:** `OracleReduction` intentionally cannot express rewinding today. Future extensions may support rewinding or multi-invocation reductions (e.g., Forking Lemmas for Schnorr-like signatures), in which case the extra assumption (that the attacker is restartable/clonable, together with its invocation bound $k > 1$) will be stated **explicitly in the security theorem** and tracked as an explicit type-level property and Pareto axis on verified leaderboards.
  - **Quantum-query (QROM) vs. quantum-advice:** Single-shot straight-line reductions handle quantum auxiliary inputs under classical oracle queries, whereas superposition oracle queries (QROM) would require a quantum query semantics beyond classical `Comp`.

---

## Comparison with Hopscotch

`ConstructiveReductions` preserves the core [Hopscotch](https://github.com/ravst/Hopscotch) game-hopping workflow (`OracleImpl`, `OracleReduction`, `goodDoubleAction`, `game_hopping`, `by_abstraction`, `by_rand_abstraction`, and hybrid proofs), while shifting the foundation to constructive, executable reductions:

- **What is stronger in `ConstructiveReductions`:**
  - **Executable, zero-`Classical.choice` reductions:** Every reduction runs directly via `AdversaryComp.exec` + `StdGen` and is checked by `#audit_constructive` / `Audit.lean` (no `PMF` or `Classical.choice` in reduction programs).
  - **Zero Mathlib & fast builds:** Compiles from scratch on bare Lean 4.36 in seconds using exact rational (`Rat`) advantages.
  - **Richer game & hop calculus:** Native `WinGame` (EUF-CMA, fixed unkeyed hash collision resistance), quantitative statistical hops (`ObsClose δ` via `StatisticalCoupling`), constructive Identical-Until-Bad (`IndProof.untilBad`), single oriented reductions per assumption (`OrientedReduction.flip`), and end-to-end query-bounded composition (`IndProof.subst`).
  - **B.6 cost models & B.4 printer lifting:** Pluggable `ResourceAlgebra` cost bounds (`Nat`, `RAMCost`, `ATCost`) and randomized adversary `Printer` lifting decoupled from probability proofs.
- **Tradeoffs compared to Hopscotch:**
  - **Explicit computable sampling:** Every sampled type in a reduction requires a `ComputableSample` bijection to `Fin card` (Hopscotch allows arbitrary noncomputable `PMF`s).
  - **No built-in Mathlib algebra:** Heavier algebraic primitives (e.g., pairings or lattices) require defining computable interfaces or importing Mathlib in a downstream semantic proof package.
  - **Less specialized `simp` sugar on distributions:** Inner `Dist`/`RFTable` rewrites are currently more explicit than Hopscotch's custom `PMF` simprocs.
  - **Standalone `*_red` definitions for strict axiom auditing:** Because Lean's `collectAxioms` walks erased `Prop` fields inside `IndProof`, audited reductions are defined as clean standalone `*_red` terms linked to `compileInd`.

---

## Composability, Key Exchange, & Comparison with Maurer's CC (CryptHOL), SSProve, and UC

### Key-Exchange Readiness

`ConstructiveReductions` is already expressive enough for standard game-based key-exchange models — passive DH / KEM (`IND-CPA` / `IND-CCA` in the ROM via `ROM.lean` and `MultiUser.lean`) as well as active **Authenticated Key Exchange (BR93 / CK / eCK)**, where a single stateful `OracleImpl` models the network execution environment (`newSession`, `send`, `revealKey`, `corrupt`, `revealState`, `test` gated by a computable `fresh` predicate) alongside `WinGame` signature assumptions (`EUF-CMA`) and `BadEventCoupling`. (Proving Schnorr-like signatures from DL via the Forking Lemma would require a future explicit rewinding extension; assuming `EUF-CMA` works straight-line today.)

### Relation to Maurer's Constructive Cryptography (CryptHOL), SSProve, and Canetti UC

Modern formal cryptography splits composability into two main approaches:

- **Canetti's Universal Composability (UC):** models interactive Turing machines (ITMs), dynamic PID/SID spawning, asynchronous scheduling, and asymptotic PPT envelopes. While necessary for arbitrary concurrent MPC, threshold protocols, and global setups (GUC), its scheduling and asymptotic boilerplate conflicts with tight, concrete Bernstein–Lange bounds (`ATCost`, memory tightness) and is rarely used for real-world protocol proofs like TLS 1.3, Signal, Noise, or KEMs.
- **Maurer's Constructive Cryptography (CC / CryptHOL) & SSProve (State-Separating Proofs):** both work with **concrete security** and **algebraic composition** of stateful oracle systems — and map almost 1-to-1 onto `ConstructiveReductions`'s existing primitives:

| CC (Maurer / CryptHOL) & SSProve Concept | Representation in `ConstructiveReductions` |
|---|---|
| CC **Resource** $\mathbf{R}$ / SSProve **Closed Package** ($\emptyset \to E$) | `OracleImpl O` — encapsulates a private `stateType` (state-separating by construction) |
| CC **Converter / Simulator** ($\pi, \sigma$) / SSProve **Open Package** ($I \to E$) | `OracleReduction Op O₁ O₂` |
| CC **Attachment** ($\pi \mathbf{R}$) / SSProve **Sequential Wiring** ($P \circ Q$) | `r.apply evalOp o` (`r ◇ o`) & `OracleReduction.rcompose` |
| CC **Sequential Composition** / SSProve **Sequential Framing** | `IndProof.reduction` + `IndProof.subst` + `Constructs.composeSeq` (`Calculus/Composition.lean`) |
| CC **Concrete Construction** ($\mathbf{R} \xrightarrow{\pi, \sigma} \mathbf{S}$) | `ObsClose` + `IndProof` + `Constructs` (`Calculus/Composition.lean`) |
| CC **Parallel Product** ($\mathbf{R}_1 \| \mathbf{R}_2$) / SSProve **Parallel Framing** ($P \| Q$) | Implemented in `Calculus/Composition.lean`: `parOracle`, `ComputableOracleImpl`, `OracleReduction.frameRight`/`frameLeft`/`parLeft`/`parRight`/`par` (all `axioms: []`), `IndProof.frameRight`/`frameLeft`/`par`, `Constructs.frameRight`/`frameLeft`, showcased in `Showcases/CCSecureChannel.lean` (DH KE + OTP → Secure Channel) |

- **What `ConstructiveReductions` adds over CryptHOL (Isabelle `spmf`) and SSProve (Rocq `SDistr`):**
  - **Executable, zero-`Classical.choice` reductions *and* simulators:** because a CC simulator $\sigma$ is just an `OracleReduction`, it is audited for zero `Classical.choice`, runnable via `AdversaryComp.exec`, and metered with exact `ATCost` and `PeakStateLe` memory bounds.
  - **Native `WinGame` & B.7 fixed-hash constructivity**, **Patarin's H-Coefficients (`HCoeff`)**, **B.4 `Printer` lifting**, and **type-enforced opaque-`Op` leaderboards**.
- **Scope boundary (vs. full Canetti UC):** like CryptHOL and SSProve, `ConstructiveReductions` drives all oracle interfaces sequentially from a single distinguisher. This fully captures active network adversaries (the distinguisher acts as the network scheduler) for KEMs, AKE, TLS-style handshakes, and Secure Channels, but does not cover Canetti-style dynamic spawning of unbounded concurrent sub-protocols sharing global setups (GUC / general MPC).

---

## Documentation

- [DESIGN.md](DESIGN.md): Architecture, design rationale, and Bernstein–Lange B.4/B.6/B.7 analysis.
- `doc/`: Live-checked [Verso](https://github.com/ma2bd/verso) manual pulling signatures and docstrings directly from the Lean source.
