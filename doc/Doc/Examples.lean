import VersoManual
import ConstructiveReductions.Examples.Proofs
import ConstructiveReductions.Examples.Defs.ROM
import ConstructiveReductions.Examples.Defs.MultiUser

open Verso.Genre Manual
open ConstructiveReductions
open ConstructiveReductions.Examples

set_option pp.rawOnError true

#doc (Manual) "Hopscotch Parity Case-Study Suite" =>

%%%
shortTitle := "Hopscotch Proofs"
%%%

`ConstructiveReductions/Examples/Proofs/` achieves full feature parity with
[ravst/Hopscotch](https://github.com/ravst/Hopscotch), covering all nine core cryptographic
reductions—from single-hop PRG and symmetric encryption proofs to the full composed ElGamal
IND-CPA-Pub chain, multi-assumption Encrypt-then-MAC IND-CCA with constructive Identical-Until-Bad,
and the non-constant-depth GGM PRF construction. Every standalone reduction (`*_red`) passes
`#audit_constructive` with *zero `Classical.choice`*.

# Length-Tripling PRG

Source: [`ConstructiveReductions/Examples/Proofs/LengthTriplingPRGSecure.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/LengthTriplingPRGSecure.lean).

Stretches a length-doubling PRG `G : PRG l l` to `lengthTriplingPRG G : PRG l (l + l)` via a
2-branch hybrid reduction (`lengthTriplingPRG_red`, weight `2`), giving the exact identity
`adv(D, G₃) = 2 * adv(R(D), G)`.

{docstring lengthTriplingPRG_red}

{docstring lengthTriplingPRG_proof}

{docstring lengthTriplingPRG_security}

# Double Symmetric Encryption

Source: [`ConstructiveReductions/Examples/Proofs/OTUCInnerImpliesOTUCDouble.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/OTUCInnerImpliesOTUCDouble.lean).

Proves that composing an inner `OTUC`-secure symmetric encryption scheme with any outer encryption
scheme preserves one-time uniform ciphertexts (`otucDouble_red`, weight `1`, zero axioms `[]`).

{docstring otucDouble_red}

{docstring otucDouble_proof}

{docstring otucDouble_security}

# IND-CPA-Rand Implies IND-CPA

Source: [`ConstructiveReductions/Examples/Proofs/IndCpaRandImpliesIndCpa.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/IndCpaRandImpliesIndCpa.lean).

Reduces Left-or-Right IND-CPA to Real-or-Random IND-CPA-Rand via a 2-branch reduction
(`indCpaRand_to_indCpa_red`, weight `2`).

{docstring indCpaRand_to_indCpa_red}

{docstring indCpaRand_to_indCpa_proof}

{docstring indCpaRand_to_indCpa_security}

# OTUC-Pub Implies One-Time Secrecy

Source: [`ConstructiveReductions/Examples/Proofs/OTUCPubImpliesOneTimeSecrecy.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/OTUCPubImpliesOneTimeSecrecy.lean).

Reduces public-key One-Time Secrecy to public-key One-Time Uniform Ciphertexts
(`otucPub_to_ots_red`, weight `2`).

{docstring otucPub_to_ots_red}

{docstring otucPub_to_ots_proof}

{docstring otucPub_to_ots_security}

# DDH Implies ElGamal OTUC-Pub

Source: [`ConstructiveReductions/Examples/Proofs/DDHImpliesElGamalOTUCPub.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/DDHImpliesElGamalOTUCPub.lean).

Proves that ElGamal over any computable `FiniteCyclicGroup G` achieves One-Time Uniform Ciphertexts
from Decisional Diffie–Hellman (`ddh_elGamal_otuc_red`, weight `1`, zero axioms `[]`), using the
bijection lemma `FiniteCyclicGroup.uniformDist_mul_left`.

{docstring ddh_elGamal_otuc_red}

{docstring ddh_elGamal_otuc_proof}

{docstring ddh_elGamal_otuc_security}

# One-Time Secrecy Implies IND-CPA-Pub

Source: [`ConstructiveReductions/Examples/Proofs/OneTimeSecrecyImpliesIndCPAPub.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/OneTimeSecrecyImpliesIndCPAPub.lean).

Uses a `q`-step indexed hybrid (`IndProof.hybrid`) to lift public-key One-Time Secrecy to
`q`-query multi-message IND-CPA-Pub (`ots_to_indCpaPub_red`, weight `q`).

{docstring ots_to_indCpaPub_red}

{docstring ots_to_indCpaPub_proof}

{docstring ots_to_indCpaPub_security}

# Composed ElGamal IND-CPA-Pub from DDH

Source: [`ConstructiveReductions/Examples/Proofs/DDHImpliesElGamalIndCPAPub.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/DDHImpliesElGamalIndCPAPub.lean).

Composes proofs 5, 4, and 6 *purely at the proof-tree level* using `IndProof.subst`—extracting the
single `2 * q`-branch DDH attack `ddh_elGamal_indCpaPub_red` with exact advantage factor `2 * q`.

{docstring ddh_elGamal_indCpaPub_proof}

{docstring ddh_elGamal_indCpaPub_red}

{docstring ddh_elGamal_indCpaPub_security}

# Encrypt-then-MAC IND-CCA

Source: [`ConstructiveReductions/Examples/Proofs/EncryptThenMacIndCca.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/EncryptThenMacIndCca.lean).

Multi-assumption reduction combining an indistinguishability assumption (`IND-CPA-Rand` for the
symmetric cipher) and a winning-game assumption (`sUF-CMA` for the MAC) via constructive
Identical-Until-Bad (`IndProof.untilBad`). Compiles into two explicit attacks: `etm_indCpa_red`
(weight `1`, axioms `[]`) and `etm_mac_red` (weight `2`).

{docstring etm_indCpa_red}

{docstring etm_mac_red}

{docstring etm_indCca_proof}

{docstring etm_indCca_security}

# Non-Constant-Depth GGM PRF from PRG

Source: [`ConstructiveReductions/Examples/Proofs/GGMSecurePRF.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Proofs/GGMSecurePRF.lean).

Goldreich–Goldwasser–Micali binary-tree PRF of depth `κ` built from a length-doubling PRG `G`.
Demonstrates nested modular hybrid composition: a `q`-step hybrid lifts single-sample `SecurePRG`
to multi-sample fresh PRG (`freshPRG_of_securePRG_proof`), a `κ`-step hybrid lifts multi-sample
fresh PRG to `ggmPRF` (`ggm_from_freshPRG_proof`), and `IndProof.subst` composes both into a
single `κ * q`-branch PRG distinguisher `ggm_prg_red`!

{docstring ggmPRF}

{docstring freshPRG_of_securePRG_proof}

{docstring ggm_from_freshPRG_proof}

{docstring ggm_prg_red}

{docstring ggm_securePRF_security}

# Programmable Random Oracle Model Combinator

Source: [`ConstructiveReductions/Examples/Defs/ROM.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Defs/ROM.lean).

Provides reusable Random Oracle Model (ROM) combinators (`ROMSpec`, `romOracle`, `ROMSchemeSpec`,
`withROM`) together with a complete constructive proof of *Hashed ElGamal `OTUC-ROM` from `DDH`*
(`HashedElGamalOTUCROM`), where both encryption (`c = (g^r, m ⊕ H(pk^r))`) and the adversary share
a live random oracle `H : G → BitVec n`. The standalone programmable-ROM reduction
`ddh_hashedElGamal_rom_red` passes `#audit_constructive` with zero `Classical.choice`, and
`ddh_hashedElGamal_rom_security` proves `adv(D, HashedElGamal-OTUC-ROM) ≤ adv(R(D), DDH) + q / |G|`
for every `q`-query ROM distinguisher via `BadEventCoupling`.

{docstring ROMSpec}

{docstring romOracle}

{docstring ROMSchemeSpec}

{docstring withROM}

{docstring HashedElGamalOTUCROM}

{docstring ddh_hashedElGamal_rom_red}

{docstring ddh_hashedElGamal_rom_proof}

{docstring ddh_hashedElGamal_rom_security}

# Generic Multi-User Oracle Combinator

Source: [`ConstructiveReductions/Examples/Defs/MultiUser.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Examples/Defs/MultiUser.lean).

Lifts any single-user oracle (`multiUserOracle`) and indistinguishability game (`multiUserGame`)
to `u` independent users sharing the indexed interface `MultiUserSpec u O : OracleSpec (Fin u × I)`.
For any pair of executable oracle implementations `(cL, cR : ComputableOracleImpl Op O)`, the
standalone zero-`Classical.choice` hybrid reduction `multiUser_hybrid_red` embeds a single-user
challenge into a uniformly chosen user `i : Fin u` while simulating sibling users locally, and
`singleUser_to_multiUser_security` proves `adv(D, MultiUser u (cL, cR)) ≤ u * adv(R_mu(D), (cL, cR))`
for unbounded adversaries.

{docstring MultiUserSpec}

{docstring multiUserOracle}

{docstring multiUserGame}

{docstring ComputableOracleImpl}

{docstring multiUser_hybrid_red}

{docstring multiUser_hybrid_proof}

{docstring singleUser_to_multiUser_security}
