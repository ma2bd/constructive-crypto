import ConstructiveReductions.Examples.Defs.Common

/-!
# Symmetric Encryption (`SymEnc`) & Security Definitions

Defines symmetric encryption schemes with explicit computable randomness, together with:
- `OTUC`: One-Time Uniform Ciphertexts (matching Hopscotch's `OTUC`)
- `IndCpaRand`: IND-CPA-Rand (real encryption vs uniform ciphertext oracle)
- `IndCpa`: Left-or-Right IND-CPA
- `IndCca`: Left-or-Right IND-CCA with challenge-ciphertext tracking
- `doubleSymEnc`: Double symmetric encryption construction (`E₁(k₁, E₂(k₂, m))`)
-/

namespace ConstructiveReductions.Examples

/-- A randomized symmetric encryption scheme with explicit computable encryption randomness. -/
structure SymEnc (Key Msg Rand Cipher : Type) where
  enc : Key → Msg → Rand → Cipher
  dec : Key → Cipher → Option Msg

/-! ### One-Time Uniform Ciphertexts (`OTUC`) -/

/-- Oracle specification for `OTUC` and `IndCpaRand`: encrypt a single message `Msg → Cipher`. -/
abbrev SymEncSpec (Msg Cipher : Type) : OracleSpec Msg := singleSpec Msg Cipher

/-- Real `OTUC` oracle: samples a fresh key per query (or single key with `q_b = 1`).
Here we model the standard single-key encryption oracle (matching Hopscotch `OTUC` with `q_b = 1`,
and `IndCpaRand` with unbounded queries). -/
def SymEnc.realOracle {Key Msg Rand Cipher : Type} [ComputableSample Key] [ComputableSample Rand]
    (E : SymEnc Key Msg Rand Cipher) : OracleImpl (SymEncSpec Msg Cipher) where
  stateType := Key
  initialState := ComputableSample.uniformDist Key
  queries m k := (ComputableSample.uniformDist Rand).map (fun r => (E.enc k m r, k))

/-- Ideal uniform ciphertext oracle: ignores `m` and returns a fresh uniform `c ← Cipher`. -/
def SymEnc.idealRandOracle (Msg Cipher : Type) [ComputableSample Cipher] :
    OracleImpl (SymEncSpec Msg Cipher) :=
  OracleImpl.stateless (SymEncSpec Msg Cipher) (fun _ => ComputableSample.uniformDist Cipher)

/-- **IND-CPA-Rand** (real encryption oracle vs uniform random ciphertext oracle). -/
def IndCpaRand {Key Msg Rand Cipher : Type} [ComputableSample Key] [ComputableSample Rand]
    [ComputableSample Cipher] (E : SymEnc Key Msg Rand Cipher) :
    IndGame (SymEncSpec Msg Cipher) where
  left  := E.realOracle
  right := SymEnc.idealRandOracle Msg Cipher

/-- **OTUC** (One-Time Uniform Ciphertexts): identical oracle pair to `IndCpaRand`,
intended for `1`-query adversaries (or single-key one-time usage). -/
abbrev OTUC {Key Msg Rand Cipher : Type} [ComputableSample Key] [ComputableSample Rand]
    [ComputableSample Cipher] (E : SymEnc Key Msg Rand Cipher) :
    IndGame (SymEncSpec Msg Cipher) :=
  IndCpaRand E

/-! ### Left-or-Right IND-CPA -/

/-- Left-or-Right encryption oracle specification: `(m₀, m₁) : Msg × Msg ↦ Cipher`. -/
abbrev LoRSpec (Msg Cipher : Type) : OracleSpec (Msg × Msg) := singleSpec (Msg × Msg) Cipher

/-- Left-or-Right IND-CPA oracle parameterized by challenge bit `b : Bool`. -/
def SymEnc.indCpaOracle {Key Msg Rand Cipher : Type} [ComputableSample Key] [ComputableSample Rand]
    (E : SymEnc Key Msg Rand Cipher) (b : Bool) : OracleImpl (LoRSpec Msg Cipher) where
  stateType := Key
  initialState := ComputableSample.uniformDist Key
  queries p k :=
    let m := if b then p.2 else p.1
    (ComputableSample.uniformDist Rand).map (fun r => (E.enc k m r, k))

/-- **IND-CPA** indistinguishability game (`b = false` vs `b = true`). -/
def IndCpa {Key Msg Rand Cipher : Type} [ComputableSample Key] [ComputableSample Rand]
    (E : SymEnc Key Msg Rand Cipher) : IndGame (LoRSpec Msg Cipher) where
  left  := E.indCpaOracle false
  right := E.indCpaOracle true

/-! ### Left-or-Right IND-CCA -/

/-- IND-CCA oracle specification: left = challenge encryption `(Msg × Msg → Cipher)`,
right = decryption `(Cipher → Option Msg)`. -/
abbrev IndCcaSpec (Msg Cipher : Type) : OracleSpec ((Msg × Msg) ⊕ Cipher) :=
  pairSpec (Msg × Msg) Cipher Cipher (Option Msg)

/-- IND-CCA oracle parameterized by challenge bit `b : Bool`:
maintains `(key, challengeCiphertexts)` and refuses to decrypt any previously returned challenge
ciphertext (returning `none`). -/
def SymEnc.indCcaOracle {Key Msg Rand Cipher : Type} [DecidableEq Cipher]
    [ComputableSample Key] [ComputableSample Rand]
    (E : SymEnc Key Msg Rand Cipher) (b : Bool) : OracleImpl (IndCcaSpec Msg Cipher) where
  stateType := Key × List Cipher
  initialState := (ComputableSample.uniformDist Key).map (fun k => (k, []))
  queries q st :=
    match q with
    | .inl p =>
      let m := if b then p.2 else p.1
      (ComputableSample.uniformDist Rand).map (fun r =>
        let c := E.enc st.1 m r
        (c, (st.1, c :: st.2)))
    | .inr c =>
      if c ∈ st.2 then Dist.pure (none, st)
      else Dist.pure (E.dec st.1 c, st)

/-- **IND-CCA** indistinguishability game (`b = false` vs `b = true`). -/
def IndCca {Key Msg Rand Cipher : Type} [DecidableEq Cipher]
    [ComputableSample Key] [ComputableSample Rand]
    (E : SymEnc Key Msg Rand Cipher) : IndGame (IndCcaSpec Msg Cipher) where
  left  := E.indCcaOracle false
  right := E.indCcaOracle true

/-! ### Double Symmetric Encryption (`doubleSymEnc`) -/

/-- Double symmetric encryption: encrypts `m` under inner scheme `E₁`, then encrypts the
resulting ciphertext under outer scheme `E₂`. -/
def doubleSymEnc {K₁ K₂ M R₁ R₂ C₁ C₂ : Type}
    (E₁ : SymEnc K₁ M R₁ C₁) (E₂ : SymEnc K₂ C₁ R₂ C₂) :
    SymEnc (K₁ × K₂) M (R₁ × R₂) C₂ where
  enc k m r := E₂.enc k.2 (E₁.enc k.1 m r.1) r.2
  dec k c := (E₂.dec k.2 c).bind (E₁.dec k.1)

end ConstructiveReductions.Examples
