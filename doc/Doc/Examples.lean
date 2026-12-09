import VersoManual
import ConstructiveCrypto.Examples.Proofs

open Verso.Genre Manual
open ConstructiveCrypto
open ConstructiveCrypto.Examples

set_option pp.rawOnError true

#doc (Manual) "Hopscotch Parity Case-Study Suite" =>

%%%
shortTitle := "Hopscotch Proofs"
%%%

`ConstructiveCrypto/Examples/Proofs/` achieves full feature parity with
[ravst/Hopscotch](https://github.com/ravst/Hopscotch), covering all nine core cryptographic
reductions—from single-hop PRG and symmetric encryption proofs to the full composed ElGamal
IND-CPA-Pub chain, multi-assumption Encrypt-then-MAC IND-CCA with constructive Identical-Until-Bad,
and the non-constant-depth GGM PRF construction. Every standalone reduction (`*_red`) passes
`#audit_constructive` with *zero `Classical.choice`*.

# 1. Length-Tripling PRG (`LengthTriplingPRGSecure.lean`)

Stretches a length-doubling PRG `G : PRG l l` to `lengthTriplingPRG G : PRG l (l + l)` via a
2-branch hybrid reduction (`lengthTriplingPRG_red`, weight `2`), giving the exact identity
`adv(D, G₃) = 2 * adv(R(D), G)`.

{docstring lengthTriplingPRG_red}

{docstring lengthTriplingPRG_proof}

{docstring lengthTriplingPRG_security}

# 2. Double Symmetric Encryption (`OTUCInnerImpliesOTUCDouble.lean`)

Proves that composing an inner `OTUC`-secure symmetric encryption scheme with any outer encryption
scheme preserves one-time uniform ciphertexts (`otucDouble_red`, weight `1`, zero axioms `[]`).

{docstring otucDouble_red}

{docstring otucDouble_proof}

{docstring otucDouble_security}

# 3. IND-CPA-Rand implies IND-CPA (`IndCpaRandImpliesIndCpa.lean`)

Reduces Left-or-Right IND-CPA to Real-or-Random IND-CPA-Rand via a 2-branch reduction
(`indCpaRand_to_indCpa_red`, weight `2`).

{docstring indCpaRand_to_indCpa_red}

{docstring indCpaRand_to_indCpa_proof}

{docstring indCpaRand_to_indCpa_security}

# 4. OTUC-Pub implies One-Time Secrecy (`OTUCPubImpliesOneTimeSecrecy.lean`)

Reduces public-key One-Time Secrecy to public-key One-Time Uniform Ciphertexts
(`otucPub_to_ots_red`, weight `2`).

{docstring otucPub_to_ots_red}

{docstring otucPub_to_ots_proof}

{docstring otucPub_to_ots_security}

# 5. DDH implies ElGamal OTUC-Pub (`DDHImpliesElGamalOTUCPub.lean`)

Proves that ElGamal over any computable `FiniteCyclicGroup G` achieves One-Time Uniform Ciphertexts
from Decisional Diffie–Hellman (`ddh_elGamal_otuc_red`, weight `1`, zero axioms `[]`), using the
bijection lemma `FiniteCyclicGroup.uniformDist_mul_left`.

{docstring ddh_elGamal_otuc_red}

{docstring ddh_elGamal_otuc_proof}

{docstring ddh_elGamal_otuc_security}

# 6. One-Time Secrecy implies Multi-Message IND-CPA-Pub (`OneTimeSecrecyImpliesIndCPAPub.lean`)

Uses a `q`-step indexed hybrid (`IndProof.hybrid`) to lift public-key One-Time Secrecy to
`q`-query multi-message IND-CPA-Pub (`ots_to_indCpaPub_red`, weight `q`).

{docstring ots_to_indCpaPub_red}

{docstring ots_to_indCpaPub_proof}

{docstring ots_to_indCpaPub_security}

# 7. Composed End-to-End ElGamal IND-CPA-Pub (`DDHImpliesElGamalIndCPAPub.lean`)

Composes proofs 5, 4, and 6 *purely at the proof-tree level* using `IndProof.subst`—extracting the
single `2 * q`-branch DDH attack `ddh_elGamal_indCpaPub_red` with exact advantage factor `2 * q`.

{docstring ddh_elGamal_indCpaPub_proof}

{docstring ddh_elGamal_indCpaPub_red}

{docstring ddh_elGamal_indCpaPub_security}

# 8. Encrypt-then-MAC IND-CCA (`EncryptThenMacIndCca.lean`)

Multi-assumption reduction combining an indistinguishability assumption (`IND-CPA-Rand` for the
symmetric cipher) and a winning-game assumption (`sUF-CMA` for the MAC) via constructive
Identical-Until-Bad (`IndProof.untilBad`). Compiles into two explicit attacks: `etm_indCpa_red`
(weight `1`, axioms `[]`) and `etm_mac_red` (weight `2`).

{docstring etm_indCpa_red}

{docstring etm_mac_red}

{docstring etm_indCca_proof}

{docstring etm_indCca_security}

# 9. Non-Constant-Depth GGM PRF from PRG (`GGMSecurePRF.lean`)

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
