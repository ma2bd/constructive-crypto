# ConstructiveCrypto

A pure Lean 4.36 framework (zero Mathlib, zero external solvers) for **constructive, black-box reduction proofs in cryptography**, inspired by **Bernstein & Lange (IACR ePrint 2012/318, Appendices B.4, B.6, and B.7)** and achieving **full feature parity with [Hopscotch](https://github.com/ravst/Hopscotch)**.

Every reduction proof from a protocol $P$ to assumptions $A_1, \dots, A_n$ is a proof-carrying AST (`IndProof` or `WinProof`) that compiles into explicit, executable, **zero-`Classical.choice`** attack programs converting an attack on $P$ into concrete attacks on $A_1, \dots, A_n$, paired with machine-checked exact rational advantage bounds and pluggable cost bounds.

**Read the live manual at [ma2bd.github.io/constructive-crypto](https://ma2bd.github.io/constructive-crypto/)** — a Verso manual (`doc/`) built as a sibling Lake package that pulls every declaration, signature, and docstring straight from the Lean source at build time.

---

## Quick Start

```bash
# Build the entire library and test binary (zero warnings, zero sorry)
lake build

# Run executable reduction smoke tests (AdversaryComp.exec + StdGen + exact Rat checks)
lake exe constructive_crypto_test

# Run the whole-library axiom & constructivity audit
lake env lean Audit.lean

# Build and render the interactive Verso manual
(cd doc && lake build && lake exe doc --output _out)
```

---

## Architecture

| Layer | Directory | Purpose |
|---|---|---|
| **Layer 1: Computable Core** | `ConstructiveCrypto/Comp/` | `ENat`, exact finite rational `Dist`, free oracle monad `Comp`, `RandOp` / `ComputableSample`, `OracleImpl`, `AdversaryComp` (+ runnable `AdversaryComp.exec`), `OracleReduction`, `OrientedReduction`, `WinReduction`, `ReductionFamily` / `WinReductionFamily` (`combine` with zero `Classical.choice`) |
| **Layer 2: Semantics** | `ConstructiveCrypto/Semantics/` | `IndGame`, `WinGame`, `signedAdvantage` / `unsignedAdvantage` / `winProbability`, quantitative `ObsClose δ`, deterministic / probabilistic / bounded state abstractions (`CorrectAbstraction`, `CorrectAbstractionBind`, `CorrectAbstractionBounded`), `StatisticalCoupling`, `UntilBadSpec` / `BadEventCoupling` (Fundamental Lemma) |
| **Layer 3: Proof-Tree Calculus** | `ConstructiveCrypto/Calculus/` | `IndAssumptions`, `WinAssumptions`, `IndProof` (with `IndProof.subst` modular composition and `IndProof.hybrid`), `WinProof`, `compileInd`, `compileWin`, `computationalSoundness_ind`, `constructive_disjunction_ind`, `computationalSoundness_win` |
| **Layer 4: Cost & B.4 Lifting** | `ConstructiveCrypto/Cost/` | Pluggable `ResourceAlgebra` (`Nat`, `RAMCost`, `ATCost` with `ATCost.product_mono`), `CostModel`, `oracleReduction_costBound`, `reductionFamily_combine_costBound`, B.4 `Printer` lifting (`b4_lift_ind_expected_unsigned`, `b4_lift_ind_overall`) |
| **Layer 5: Tactics & Audit** | `ConstructiveCrypto/Tactic/` & `Audit.lean` | `obs_eq`, `obs_eq_bounded`, `by_abstraction`, `by_rand_abstraction`, `game_hopping`, `game_hopping_reduce_assumption`, `game_hopping_until_bad`, `#audit_constructive`, and whole-library `Audit.lean` |

---

## Hopscotch Feature Parity Suite (`ConstructiveCrypto/Examples/Proofs/`)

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

## Bernstein–Lange B.4 / B.6 / B.7 Showcases (`ConstructiveCrypto/Examples/Showcases/`)

- **Appendix B.7 (`HashThenPrfMac.lean`)**: Constructive EUF-CMA security of $E_k \circ H$ for a **single fixed unkeyed hash function** $H$, compiling any forger into explicit 0-`Classical.choice` PRF distinguisher `hashMac_prf_red` (`[propext]`) and concrete collision finder `hashMac_cr_red` (`[]`), with exact bound $\mathrm{adv}_{\mathrm{EUF\text{-}CMA}} \le \mathrm{adv}_{\mathrm{PRF}} + \Pr[\mathrm{CR}_H] + 1/|\mathrm{Tag}|$ and native 3-step `WinProof` packaging (`hashThenPrfMac_winProof`).
- **Appendix B.6 (`StatisticalAndCostShowcase.lean`)**: Quantitative statistical closeness (`zeroAvoidance_obsClose`, bound $q / 2^n$ via `StatisticalCoupling`) plus mechanized cost bounds for actual compiled reductions under both Bernstein–Lange's `ATCost` (`ddhToElGamalRed_atCostBound`) and `RAMCost` (`lengthTriplingPRG_ramCostBound`).
- **Appendix B.4 (`B4PrinterShowcase.lean`)**: Generic lifting of compiled ElGamal (`b4_elGamal_printer_lifting`) and Encrypt-then-MAC (`b4_etm_overall_lifting`) proofs to randomized adversary `Printer`s.

---

## Constructivity Guarantee (`Audit.lean`)

`lake env lean Audit.lean` checks every non-internal constant in `ConstructiveCrypto.*`:
1. **Zero** `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` anywhere in the library.
2. **Zero `Classical.choice`** across every executable program and reduction definition (`Comp.*`, `AdversaryComp.exec`, syntactic `OracleReduction.*`, `OrientedReduction.*`, `WinReduction.*`, `ReductionFamily.*`, `WinReductionFamily.*`, and every standalone `*_red` reduction).

---

## Documentation

- [DESIGN.md](DESIGN.md): Architecture, design rationale, and Bernstein–Lange B.4/B.6/B.7 analysis.
- `doc/`: Live-checked [Verso](https://github.com/ma2bd/verso) manual pulling signatures and docstrings directly from the Lean source.
