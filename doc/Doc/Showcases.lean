import VersoManual
import ConstructiveCrypto.Examples.Showcases

open Verso.Genre Manual
open ConstructiveCrypto
open ConstructiveCrypto.Examples

set_option pp.rawOnError true

#doc (Manual) "Bernstein-Lange Showcases and Runtime Tests" =>

%%%
shortTitle := "B.4 / B.6 / B.7 Showcases"
%%%

Beyond Hopscotch parity, `ConstructiveCrypto/Examples/Showcases/` directly showcases the three
distinguishing features of Bernstein–Lange (2012/318) Appendices B.7, B.6, and B.4, backed by live
executable runtime tests in `Main.lean`.

# Hash-then-PRF MAC with Fixed Unkeyed Hash

Source: [`ConstructiveCrypto/Examples/Showcases/HashThenPrfMac.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Examples/Showcases/HashThenPrfMac.lean) (Bernstein–Lange Appendix B.7).

In Bernstein–Lange Appendix B.7, a reduction from `E_k ∘ H` (hash-then-PRF MAC) to PRF security of
`E` and collision resistance of a *single fixed unkeyed hash function* `H : FixedHash Msg Digest`
must never pretend that `H` was sampled from a keyed family or invoke a non-constructive
existential collision assumption.

Instead, our reduction compiles any EUF-CMA forger `A` into *two* explicit, executable,
zero-`Classical.choice` programs:
* `hashMac_prf_red H`: turns `A` into a PRF distinguisher against `F` (axioms: `[propext]`).
* `hashMac_cr_red H`: simulates an ideal random function locally, logs queried messages, and
  explicitly extracts a concrete colliding pair `(m, m*)` with `m ≠ m* ∧ H.eval m = H.eval m*`
  (axioms: `[]`).

`hashThenPrfMac_eufcma_security` proves the exact bound
`winProbability A (EUF-CMA) ≤ adv(PRF) + Pr[hashMac_cr_red finds collision] + 1 / |Tag|`, and
`hashThenPrfMac_winProof` packages the entire derivation natively as a 3-step `WinProof` tree!

{docstring hashMac_prf_red}

{docstring findCollision}

{docstring hashMac_cr_red}

{docstring hashThenPrfMac_eufcma_security}

{docstring hashThenPrfMac_winProof}

# Statistical Closeness and Pluggable Cost Models

Source: [`ConstructiveCrypto/Examples/Showcases/StatisticalAndCostShowcase.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Examples/Showcases/StatisticalAndCostShowcase.lean) (Bernstein–Lange Appendix B.6).

Demonstrates both halves of Appendix B.6:
1. *Quantitative Statistical Hop (`zeroAvoidance_obsClose`)*: proves via `StatisticalCoupling`
   that a uniform `BitVec n` sampler and a zero-avoiding sampler have statistical distance at most
   `q / 2^n` over `q` queries, and embeds the hop directly into `IndProof` (`zeroAvoidance_proof`).
2. *Pluggable Cost Composition*: certifies concrete resource bounds for our actual compiled
   ElGamal DDH reduction under Bernstein–Lange's `ATCost` (area × time) model
   (`ddhToElGamalRed_atCostBound`), and for our combined 2-branch Length-Tripling PRG reduction
   under `RAMCost` (`lengthTriplingPRG_ramCostBound`).

{docstring zeroAvoidance_obsClose}

{docstring zeroAvoidance_proof}

{docstring ddhToElGamalRed_atCostBound}

{docstring lengthTriplingPRG_ramCostBound}

# Randomized Printer Lifting Showcases

Source: [`ConstructiveCrypto/Examples/Showcases/B4PrinterShowcase.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/ConstructiveCrypto/Examples/Showcases/B4PrinterShowcase.lean) (Bernstein–Lange Appendix B.4).

Applies our generic B.4 printer-lifting theorems directly to real compiled proofs:
* `b4_elGamal_printer_lifting`: lifts the composed ElGamal `IND-CPA-Pub → DDH` proof to any
  randomized adversary printer `B`, proving expected unsigned advantage bounds automatically.
* `b4_etm_overall_lifting`: lifts the multi-assumption Encrypt-then-MAC `IND-CCA` proof to any
  randomized adversary printer `B`, proving the overall advantage bound across both `IND-CPA-Rand`
  and `sUF-CMA` assumptions.

{docstring b4_elGamal_printer_lifting}

{docstring b4_etm_overall_lifting}

# Executable Smoke Tests

Source: [`Main.lean`](https://github.com/ma2bd/constructive-crypto/blob/main/Main.lean).

Running `lake exe constructive_crypto_test` executes four end-to-end runtime verification suites
using `AdversaryComp.exec` + `StdGen` and cross-checks exact rational distributions (`Dist.probBool`):

* *ElGamal OTUC-Pub → DDH* over `AddCyclicGroup 6` (order 7): verifies 200/200 real DDH hits vs
  random DDH (~200/7) and exact rational advantage `6/7 = 6/7`.
* *Length-Tripling PRG*: executes the 2-branch combined reduction on a concrete broken `PRG 2 2`
  and verifies the exact rational identity `adv(D, G₃) = 15/16 = 2 * adv(R(D), G)`.
* *B.7 `E_k ∘ H` Fixed-Hash Collision Extraction*: runs `hashMac_cr_red` on a concrete colliding
  forger for 6-bit→3-bit truncation hash `H`, verifying that `AdversaryComp.exec` extracts the actual
  collision pair `(5, 13)` with `H(5) = H(13) = 5` at runtime.
* *Composed ElGamal IND-CPA-Pub → DDH*: executes the `IndProof.subst`-composed 4-branch DDH
  distinguisher and verifies `advPub = 1 = 4 * advDDH`.
