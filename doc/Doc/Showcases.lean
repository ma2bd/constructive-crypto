import VersoManual
import ConstructiveReductions.Examples.Showcases

open Verso.Genre Manual
open ConstructiveReductions
open ConstructiveReductions.Examples

set_option pp.rawOnError true

#doc (Manual) "Bernstein-Lange Showcases and Runtime Tests" =>

%%%
shortTitle := "B.4 / B.6 / B.7 Showcases"
%%%

Beyond Hopscotch parity, `ConstructiveReductions/Examples/Showcases/` directly showcases the three
distinguishing features of Bernstein–Lange (2012/318) Appendices B.7, B.6, and B.4, backed by live
executable runtime tests in `Main.lean`.

# Hash-then-PRF MAC with Fixed Unkeyed Hash

Source: [`ConstructiveReductions/Examples/Showcases/HashThenPrfMac.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/HashThenPrfMac.lean) (Bernstein–Lange Appendix B.7).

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

Source: [`ConstructiveReductions/Examples/Showcases/StatisticalAndCostShowcase.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/StatisticalAndCostShowcase.lean) (Bernstein–Lange Appendix B.6).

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

Source: [`ConstructiveReductions/Examples/Showcases/B4PrinterShowcase.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/B4PrinterShowcase.lean) (Bernstein–Lange Appendix B.4).

Applies our generic B.4 printer-lifting theorems directly to real compiled proofs:
* `b4_elGamal_printer_lifting`: lifts the composed ElGamal `IND-CPA-Pub → DDH` proof to any
  randomized adversary printer `B`, proving expected unsigned advantage bounds automatically.
* `b4_etm_overall_lifting`: lifts the multi-assumption Encrypt-then-MAC `IND-CCA` proof to any
  randomized adversary printer `B`, proving the overall advantage bound across both `IND-CPA-Rand`
  and `sUF-CMA` assumptions.

{docstring b4_elGamal_printer_lifting}

{docstring b4_etm_overall_lifting}

# Three-Round Luby-Rackoff Feistel Cipher

Source: [`ConstructiveReductions/Examples/Defs/PRP.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Defs/PRP.lean) and [`ConstructiveReductions/Examples/Showcases/LubyRackoffFeistel.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/LubyRackoffFeistel.lean).

Standard-model proof that a 3-round Luby–Rackoff Feistel network `feistel3 F` built from any
pseudorandom function `F : PRF Key (BitVec n) (BitVec n)` is a secure pseudorandom permutation
(`SecurePRP (feistel3 F)`), using zero Random Oracle assumptions:

* *Tight PRP/PRF Switching Lemma (`prf_prp_switching`)*: proved via `IndexedStatisticalCoupling`
  with step error `k / |α|`, yielding the exact birthday bound `(q(q-1)/2) / |α|` (plus a looser
  `prf_prp_switching_coarse` bound `q² / |α|` for leaderboard comparison).
* *Zero-`Classical.choice` Weight-3 PRF Reduction (`feistel3_prf_red`)*: replaces the three Feistel
  rounds one by one with independent lazy random functions (`feistel3_red1`, `feistel3_red2`,
  `feistel3_red3`).
* *Bellare–Rogaway Deferred-`RF₁` Coupling*: couples `(RF₁, RF₂, RF₃)` against an ideal `2n`-bit
  random function via `BadEventCoupling` (`feistel3_prp_tight_security` with statistical loss
  `q(q-1)/2^n + (q(q-1)/2)/2^(2n)`), strictly dominating the coarse bound
  `feistel3_prp_coarse_security` (`feistel3_tight_strictly_dominates_coarse`).

{docstring idealPRPOracle}

{docstring SecurePRP}

{docstring prf_prp_switching}

{docstring feistel3}

{docstring feistel3_prf_red}

{docstring feistel3_prp_tight_security}

{docstring feistel3_prp_coarse_security}

{docstring feistel3_tight_strictly_dominates_coarse}

# Tight Weight-Two ElGamal Random-Self-Reducibility

Source: [`ConstructiveReductions/Examples/Showcases/ElGamalTightIndCpaPub.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/ElGamalTightIndCpaPub.lean).

Constructive proof of Bellare–Boldyreva–Micali random-self-reducibility for multi-message ElGamal
`IND-CPA-Pub` over any `PrimeOrderCyclicGroup G` (valid for unbounded `.top` queries!):

* *Constant Weight `2` (`ddh_elGamal_tight_indCpaPub_red`)*: embeds a single DDH challenge
  `(g^a, g^b, g^z)` into every encryption query by re-randomizing with fresh scalars `u, v ← Fin |G|`
  (`((g^b)^u · g^v, m · (g^z)^u · (g^a)^v)`), paying `4 pow + 3 mul` per query instead of a linear
  `2q` hybrid loss.
* *Unbounded-Query Statistical Core*: uses `obsClose_top_of_statisticalCoupling` to prove that
  whenever `c ≠ a * s (mod |G|)` (probability `1 - 1/|G|`), every re-randomized ciphertext is
  exact uniform in `G × G` regardless of the message `m`, giving `statLoss = 1 / |G|`.

{docstring ddhTightRerandRed}

{docstring ddh_elGamal_tight_indCpaPub_red}

{docstring ddh_elGamal_tight_indCpaPub_proof}

{docstring ddh_elGamal_tight_indCpaPub_security}

# Randomized PRF-Pad via Patarin H-Coefficients

Source: [`ConstructiveReductions/Examples/Showcases/HCoeffPrfPad.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/HCoeffPrfPad.lean).

End-to-end showcase of `ConstructiveReductions.Semantics.HCoeff` (`obsClose_of_hCoeff`) and
zero-memory certification (`OracleReduction.PeakStateLe`) on randomized IV-PRF symmetric encryption
`Enc_k(m; r) = (r, m ⊕ F_k(r))`:

* *Zero-Memory, Zero-`Classical.choice` PRF Reduction (`prfPad_prf_red`)*: stateless weight-1
  reduction certified with peak state footprint `0` words (`prfPadRed_peakStateLe`).
* *Exact Good-Transcript Interpolation (`rfPad_hCoeff_obsClose`)*: defines the bad-transcript event
  as any repeated nonce `r` (ideal probability at most `(q(q-1)/2) / 2^n`), shows exact equality
  `interpProb oReal τ = interpProb oIdeal τ` (`epsRatio = 0`) on every nonce-distinct transcript,
  and applies `obsClose_of_hCoeff` to prove `prfPad_indCpaRand_hCoeff_security` with tight birthday
  loss `(q(q-1)/2) / 2^n`.

{docstring prfPadSymEnc}

{docstring prfPadRed}

{docstring prfPad_prf_red}

{docstring prfPadRed_peakStateLe}

{docstring rfPad_hCoeff_obsClose}

{docstring prfPad_indCpaRand_proof}

{docstring prfPad_indCpaRand_hCoeff_security}

# Composable DH Key Exchange and Secure Channel

Source: [`ConstructiveReductions/Examples/Showcases/CCSecureChannel.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Showcases/CCSecureChannel.lean).

End-to-end Maurer Constructive Cryptography (CC) / SSProve composition showcase turning two
independent authentic channels `AuthKE ‖ AuthMsg` into an ideal confidential authentic channel
`Sec` via algebraic framing and sequential composition:

* *Component 1 — Diffie–Hellman Key Exchange (`dhKE_constructs`)*: proves `AuthKE ──► Key` from
  `DDH` using executable protocol `dhKEProtocol`, simulator `dhKESimulator`, and weight-1
  reduction `ddhToKERed` (all `axioms: []`).
* *Component 2 — Group One-Time Pad (`otpChannel_constructs`)*: proves `Key ‖ AuthMsg ──► Sec`
  information-theoretically (`statLoss = 0`, zero assumptions!) using executable `otpProtocolExt`
  and `otpSimulator` (all `axioms: []`).
* *Algebraic Composition (`dhSecChannel_constructs`)*: chains `dhKE_constructs.frameRight` with
  `otpChannel_constructs` via `Constructs.composeSeq` — with *zero* monolithic game-hopping —
  to obtain `AuthKE ‖ AuthMsg ──► Sec` for arbitrary unbounded adversaries.
* *Beyond CryptHOL and SSProve*: `dhSecChannelProtocol`, `dhSecChannelSimulator`, and
  `dhSecChannel_ddh_red` all pass `#audit_constructive` with `axioms: []`, run live in `Main.lean`,
  and `dhSecChannelSimulator_peakStateLe` certifies that the composed simulator occupies at most
  *`3` memory words* across arbitrary unbounded queries!

{docstring authChannelComputable}

{docstring idealKeyResource}

{docstring idealSecChannel}

{docstring dhKE_constructs}

{docstring otpChannel_constructs}

{docstring dhSecChannel_constructs}

{docstring dhSecChannelProtocol}

{docstring dhSecChannelSimulator}

{docstring dhSecChannelSimulator_peakStateLe}

{docstring dhSecChannel_ddh_red}

{docstring dhSecChannel_security}

# Executable Smoke Tests

Source: [`Main.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/Main.lean).

Running `lake exe constructive_reductions_test` executes twelve end-to-end runtime verification suites
using `AdversaryComp.exec` + `StdGen`, cross-checking exact rational distributions (`Dist.probBool`)
and printing live verified leaderboards:

* *ElGamal OTUC-Pub → DDH* over `AddCyclicGroup 6` (order 7): verifies 200/200 real DDH hits vs
  random DDH (~200/7) and exact rational advantage `6/7 = 6/7`.
* *Length-Tripling PRG*: executes the 2-branch combined reduction on a concrete broken `PRG 2 2`
  and verifies the exact rational identity `adv(D, G₃) = 15/16 = 2 * adv(R(D), G)`.
* *B.7 `E_k ∘ H` Fixed-Hash Collision Extraction*: runs `hashMac_cr_red` on a concrete colliding
  forger for 6-bit→3-bit truncation hash `H`, verifying that `AdversaryComp.exec` extracts the actual
  collision pair `(5, 13)` with `H(5) = H(13) = 5` at runtime.
* *Composed ElGamal IND-CPA-Pub → DDH*: executes the `IndProof.subst`-composed 4-branch DDH
  distinguisher and verifies `advPub = 1 = 4 * advDDH`.
* *3-Round Luby–Rackoff Feistel PRP → PRF*: checks bijectivity of `feistel3`, executes the weight-3
  PRF reduction against a linear toy PRF on `BitVec 2`, and checks `advPRP = 11/15 ≤ 3 * advPRF + 9/16`.
* *Tight Weight-2 ElGamal IND-CPA-Pub → DDH*: executes `ddh_elGamal_tight_indCpaPub_red` over
  `AddCyclicGroup 6` and confirms exact tightness `advPub = 1 = 2 * (3/7) + 1/7`.
* *Live Verified Proof Leaderboards*: prints the ranked Feistel (`n=16, q=32`) and ElGamal (`|G|=11`,
  both `q=2` and `q=64` regimes) leaderboards and asserts Pareto dominance / frontier invariants.
* *PRF-Pad `IND-CPA-Rand` via H-Coefficients*: runs `prfPad_prf_red` on a degenerate 2-bit PRF and
  verifies the exact birthday bound `advEnc = 3/4 ≤ advPRF + 1/4`.
* *Programmable ROM Hashed ElGamal `OTUC-ROM` → DDH*: executes `ddh_hashedElGamal_rom_red` over
  `AddCyclicGroup 6` with 2-bit ROM pads and verifies `advROM = 3/4 ≤ advDDH + 3/7`.
* *Generic Multi-User Hybrid Combinator*: executes `multiUser_hybrid_red` on a 2-user biased coin
  game and confirms `advMU = 3/4 = 2 * advSU`.
* *6-Axis Scheme-Design Leaderboard*: prints the live `DDH → IND-CPA-Pub` scheme leaderboard with
  memory-aware `ATCost` and certifies that `ElGamal + Tight RSR (0-mem)` strictly dominates
  `ElGamal + Tight RSR (cached)` while `{Hybrid (2q), Tight RSR (0-mem)}` form the 2-point frontier.
* *Composable CC/SSProve DH Key Exchange + OTP → Secure Channel*: runs `dhSecChannelProtocol`,
  `dhSecChannelSimulator`, and `dhSecChannel_ddh_red` over `AddCyclicGroup 6`, confirming exact
  Alice→Bob message availability (`1/1`) in both worlds and exact rational tightness
  `advChan = 6/7 = advDDH`.
