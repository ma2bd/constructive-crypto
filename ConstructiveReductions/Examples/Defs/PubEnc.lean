import ConstructiveReductions.Examples.Defs.Common

/-!
# Finite Cyclic Groups, DDH, Public-Key Encryption & ElGamal

Defines:
- `FiniteCyclicGroup`: a computable finite cyclic group of order `q > 0` with generator `g`,
  exponentiation `g^x`, group operation, inverse, and bijection lemmas (zero Mathlib!), plus
  a concrete executable instance `AddCyclicGroup q` (`Fin q` under modular addition) for tests.
- `DecisionalDH`: the Decisional Diffie–Hellman assumption `(g^a, g^b, g^(a*b))` vs `(g^a, g^b, g^c)`.
- `PubEnc` and `elGamal`: public-key encryption and ElGamal over any `FiniteCyclicGroup`.
- `OneTimeUniformCiphertextsPub`, `OneTimeSecrecy`, and `IndCpaPub`.
-/

namespace ConstructiveReductions.Examples

/-- A computable finite cyclic group `G` of order `order > 0` with generator `gen`,
group operation `mul`, identity `one`, inverse `inv`, and computable exponentiation `pow`. -/
class FiniteCyclicGroup (G : Type) where
  order       : Nat
  order_pos   : 0 < order
  gen         : G
  one         : G
  mul         : G → G → G
  inv         : G → G
  pow         : G → Nat → G
  log         : G → Fin order
  pow_gen_log : ∀ h : G, pow gen (log h).val = h
  log_pow_gen : ∀ x : Fin order, log (pow gen x.val) = x
  mul_assoc   : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  mul_comm    : ∀ a b : G, mul a b = mul b a
  one_mul     : ∀ a : G, mul one a = a
  inv_mul     : ∀ a : G, mul (inv a) a = one
  pow_mul     : ∀ (h : G) (a b : Nat), pow (pow h a) b = pow h (a * b)
  pow_mod     : ∀ (a : Nat), pow gen (a % order) = pow gen a

namespace FiniteCyclicGroup

variable {G : Type} [grp : FiniteCyclicGroup G]

/-- Every `FiniteCyclicGroup G` automatically has a computable uniform sampler `ComputableSample G`
via `x ↦ gen^x`! -/
instance instComputableSample : ComputableSample G where
  card := grp.order
  card_pos := grp.order_pos
  decode i := grp.pow grp.gen i.val
  encode h := grp.log h
  left_inv i := grp.log_pow_gen i
  right_inv h := grp.pow_gen_log h

/-- Scalar exponent ring `Fin grp.order` has a direct computable uniform sampler. -/
instance instComputableSampleScalar : ComputableSample (Fin grp.order) where
  card := grp.order
  card_pos := grp.order_pos
  decode := id
  encode := id
  left_inv _ := rfl
  right_inv _ := rfl

@[simp_dist] theorem uniformDist_scalar :
    ComputableSample.uniformDist (Fin grp.order) = Dist.uniformFin grp.order grp.order_pos :=
  Dist.map_id _

/-- Left multiplication by any fixed group element `m` is a bijection, so it preserves the
uniform distribution over `G`! (Key lemma for ElGamal's `DDH → OTUC-Pub` proof.) -/
@[simp_dist] theorem uniformDist_mul_left (m : G) :
    (ComputableSample.uniformDist G).map (fun h => grp.mul m h) =
    ComputableSample.uniformDist G := by
  apply ComputableSample.uniformDist_map_bijective (fun h => grp.mul m h)
  · intro x y hxy
    have h1 := congrArg (grp.mul (grp.inv m)) hxy
    rw [← grp.mul_assoc, ← grp.mul_assoc, grp.inv_mul, grp.one_mul, grp.one_mul] at h1
    exact h1
  · intro y
    refine ⟨grp.mul (grp.inv m) y, ?_⟩
    rw [← grp.mul_assoc, grp.mul_comm m (grp.inv m), grp.inv_mul, grp.one_mul]

/-- Right multiplication by any fixed group element `m` preserves the uniform distribution over `G`. -/
@[simp_dist] theorem uniformDist_mul_right (m : G) :
    (ComputableSample.uniformDist G).map (fun h => grp.mul h m) =
    ComputableSample.uniformDist G := by
  have hfn : (fun h : G => grp.mul h m) = (fun h => grp.mul m h) := by
    funext h; exact grp.mul_comm h m
  rw [hfn]
  exact uniformDist_mul_left m

/-- Sampling `c ← Fin order` uniformly and computing `gen^c` yields `uniformDist G`. -/
@[simp_dist] theorem uniformFin_map_pow_gen :
    (Dist.uniformFin grp.order grp.order_pos).map (fun c => grp.pow grp.gen c.val) =
    ComputableSample.uniformDist G := rfl

end FiniteCyclicGroup

/-- Concrete executable finite cyclic group of order `n + 1`: `Fin (n + 1)` under addition
mod `n + 1`, with generator `1 % (n + 1)`. Useful for `#eval` smoke tests! -/
structure AddCyclicGroup (n : Nat) where
  val : Fin (n + 1)
  deriving DecidableEq, Repr

instance (n : Nat) : FiniteCyclicGroup (AddCyclicGroup n) where
  order := n + 1
  order_pos := Nat.succ_pos n
  gen := ⟨⟨1 % (n + 1), Nat.mod_lt 1 (Nat.succ_pos n)⟩⟩
  one := ⟨⟨0, Nat.succ_pos n⟩⟩
  mul a b := ⟨⟨(a.val.val + b.val.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩
  inv a := ⟨⟨(n + 1 - a.val.val) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩
  pow a k := ⟨⟨(a.val.val * k) % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩⟩
  log a := a.val
  pow_gen_log h := by
    rcases h with ⟨⟨v, hv⟩⟩
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt hv]
  log_pow_gen x := by
    apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.one_mul, Nat.mod_eq_of_lt x.isLt]
  mul_assoc a b c := by
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  mul_comm a b := by
    congr 1; apply Fin.ext; dsimp
    rw [Nat.add_comm]
  one_mul a := by
    congr 1; apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.val.isLt]
  inv_mul a := by
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod]
    have hle : a.val.val ≤ n + 1 := Nat.le_of_lt a.val.isLt
    have hsub : n + 1 - a.val.val + a.val.val = n + 1 := Nat.sub_add_cancel hle
    rw [hsub, Nat.mod_self]
  pow_mul h a b := by
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_mul_mod, Nat.mul_assoc]
  pow_mod a := by
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mul_mod_mod]

/-- A finite cyclic group of prime order (`1 < order` and every nonzero residue `a ∈ {1, ..., order - 1}`
has a multiplicative inverse modulo `order`), together with the exponent addition law
`g^(a + b) = g^a * g^b`. Required for Bellare–Boldyreva–Micali random-self-reducibility of DDH. -/
class PrimeOrderCyclicGroup (G : Type) extends FiniteCyclicGroup G where
  /-- Exponent addition law on the generator: `g^(a + b) = g^a * g^b`. -/
  pow_add      : ∀ a b : Nat, pow gen (a + b) = mul (pow gen a) (pow gen b)
  /-- Group order is strictly greater than `1`. -/
  one_lt_order : 1 < order
  /-- Every nonzero residue modulo `order` has a multiplicative inverse modulo `order` (primality). -/
  mul_inv_mod  : ∀ a : Nat, 0 < a → a < order → ∃ inv : Nat, (a * inv) % order = 1

/-- `AddCyclicGroup 6` has prime order `7`. -/
instance : PrimeOrderCyclicGroup (AddCyclicGroup 6) where
  pow_add a b := by
    change AddCyclicGroup.mk ⟨(1 % 7 * (a + b)) % 7, _⟩ =
      AddCyclicGroup.mk ⟨((1 % 7 * a) % 7 + (1 % 7 * b) % 7) % 7, _⟩
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
  one_lt_order := by decide
  mul_inv_mod a hpos hlt := by
    change a < 7 at hlt
    match a with
    | 1 => exact ⟨1, by decide⟩
    | 2 => exact ⟨4, by decide⟩
    | 3 => exact ⟨5, by decide⟩
    | 4 => exact ⟨2, by decide⟩
    | 5 => exact ⟨3, by decide⟩
    | 6 => exact ⟨6, by decide⟩
    | 0 => omega
    | _ + 7 => omega

/-- `AddCyclicGroup 10` has prime order `11`. -/
instance : PrimeOrderCyclicGroup (AddCyclicGroup 10) where
  pow_add a b := by
    change AddCyclicGroup.mk ⟨(1 % 11 * (a + b)) % 11, _⟩ =
      AddCyclicGroup.mk ⟨((1 % 11 * a) % 11 + (1 % 11 * b) % 11) % 11, _⟩
    congr 1; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]
  one_lt_order := by decide
  mul_inv_mod a hpos hlt := by
    change a < 11 at hlt
    match a with
    | 1 => exact ⟨1, by decide⟩
    | 2 => exact ⟨6, by decide⟩
    | 3 => exact ⟨4, by decide⟩
    | 4 => exact ⟨3, by decide⟩
    | 5 => exact ⟨9, by decide⟩
    | 6 => exact ⟨2, by decide⟩
    | 7 => exact ⟨8, by decide⟩
    | 8 => exact ⟨7, by decide⟩
    | 9 => exact ⟨5, by decide⟩
    | 10 => exact ⟨10, by decide⟩
    | 0 => omega
    | _ + 11 => omega

/-! ### Decisional Diffie–Hellman (`DecisionalDH`) -/

/-- Oracle specification for DDH: single query `()` returns `(g^a, g^b, g^z)`. -/
abbrev DDHSpec (G : Type) : OracleSpec Unit := singleSpec Unit (G × G × G)

/-- Real DDH oracle: samples `a, b ← Fin order` at setup and returns `(g^a, g^b, g^(a*b))`. -/
def ddhRealOracle (G : Type) [grp : FiniteCyclicGroup G] : OracleImpl (DDHSpec G) where
  stateType := G × G × G
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).map fun b =>
      (grp.pow grp.gen a.val, grp.pow grp.gen b.val, grp.pow grp.gen (a.val * b.val))
  queries _ st := Dist.pure (st, st)

/-- Ideal DDH oracle: samples `a, b, c ← Fin order` at setup and returns `(g^a, g^b, g^c)`. -/
def ddhIdealOracle (G : Type) [grp : FiniteCyclicGroup G] : OracleImpl (DDHSpec G) where
  stateType := G × G × G
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
    (Dist.uniformFin grp.order grp.order_pos).map fun c =>
      (grp.pow grp.gen a.val, grp.pow grp.gen b.val, grp.pow grp.gen c.val)
  queries _ st := Dist.pure (st, st)

/-- **Decisional Diffie–Hellman (`DecisionalDH`)** indistinguishability game. -/
def DecisionalDH (G : Type) [FiniteCyclicGroup G] : IndGame (DDHSpec G) where
  left  := ddhRealOracle G
  right := ddhIdealOracle G

/-! ### Public-Key Encryption (`PubEnc`) & ElGamal -/

/-- A randomized public-key encryption scheme with explicit computable randomness. -/
structure PubEnc (PubKey SecKey Msg KeyRand EncRand Cipher : Type) where
  keygen : KeyRand → PubKey × SecKey
  enc    : PubKey → Msg → EncRand → Cipher
  dec    : SecKey → Cipher → Option Msg

/-- **ElGamal Public-Key Encryption** over any `FiniteCyclicGroup G`:
- `keygen sk = (g^sk, sk)`
- `enc pk m r = (g^r, m * pk^r)`
- `dec sk (c₁, c₂) = some (c₂ * (c₁^sk)⁻¹)`. -/
def elGamal (G : Type) [grp : FiniteCyclicGroup G] :
    PubEnc G (Fin grp.order) G (Fin grp.order) (Fin grp.order) (G × G) where
  keygen sk := (grp.pow grp.gen sk.val, sk)
  enc pk m r := (grp.pow grp.gen r.val, grp.mul m (grp.pow pk r.val))
  dec sk c := some (grp.mul c.2 (grp.inv (grp.pow c.1 sk.val)))

/-! ### Public-Key Security Definitions (`OTUC-Pub`, `OneTimeSecrecy`, `IndCpaPub`) -/

/-- Public-key oracle exposing `(getPK : Unit → PubKey)` and `(enc : Msg → Cipher)`. -/
abbrev PubEncSpec (PubKey Msg Cipher : Type) : OracleSpec (Unit ⊕ Msg) :=
  pairSpec Unit PubKey Msg Cipher

/-- Public-key Left-or-Right oracle exposing `(getPK : Unit → PubKey)` and `(lor : Msg × Msg → Cipher)`. -/
abbrev PubLoRSpec (PubKey Msg Cipher : Type) : OracleSpec (Unit ⊕ (Msg × Msg)) :=
  pairSpec Unit PubKey (Msg × Msg) Cipher

/-- Real public-key encryption oracle: generates `(pk, sk)` at setup, answers `.inl ()` with `pk`,
and answers `.inr m` with `E.enc pk m r` for fresh uniform `r`. -/
def PubEnc.realOracle {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) : OracleImpl (PubEncSpec PK M C) where
  stateType := PK × SK
  initialState := (ComputableSample.uniformDist KR).map E.keygen
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr m  => (ComputableSample.uniformDist ER).map (fun r => (E.enc st.1 m r, st))

/-- Ideal public-key uniform ciphertext oracle: generates `(pk, sk)` at setup, answers `.inl ()`
with `pk`, and answers `.inr m` with a fresh uniform ciphertext `c ← C`. -/
def PubEnc.idealRandOracle {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample C]
    (E : PubEnc PK SK M KR ER C) : OracleImpl (PubEncSpec PK M C) where
  stateType := PK × SK
  initialState := (ComputableSample.uniformDist KR).map E.keygen
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr _  => (ComputableSample.uniformDist C).map (fun c => (c, st))

/-- **One-Time Uniform Ciphertexts for Public-Key Encryption (`OneTimeUniformCiphertextsPub`)**:
real encryption vs uniform ciphertext (intended for 1 encryption query, matching Hopscotch!).
Here we encode the single-shot challenge directly as `SinglePubEncSpec`: query `m : Msg` returns
`(pk, c)` — or even cleaner, `PubEncSpec` with `q_b = 1` encryption query!
To keep query bounds completely clean (since `AdversaryQueryLe` counts all oracle calls), we also
provide the exact single-shot `OTUC-Pub` oracle where `State = PK` is returned alongside the
ciphertext or queried via `singleSpec Msg (PK × C)` / `PubEncSpec`! Let's follow Hopscotch's
exact interface: `PubEncSpec` where `otucPubReal` and `otucPubIdeal` sample a single encryption
(returning `Option Cipher` after the first encryption query, so `q_b = .top` works cleanly!). -/
def PubEnc.otucPubReal {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) : OracleImpl (pairSpec Unit PK M (Option C)) where
  stateType := PK × Bool
  initialState := (ComputableSample.uniformDist KR).map (fun kr => ((E.keygen kr).1, false))
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr m  =>
      if st.2 then Dist.pure (none, st)
      else (ComputableSample.uniformDist ER).map (fun r => (some (E.enc st.1 m r), (st.1, true)))

/-- Ideal 1-shot `OTUC-Pub` oracle: returns `some c` for uniform `c ← C` on the first query,
and `none` on subsequent queries. -/
def PubEnc.otucPubIdeal {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample C]
    (E : PubEnc PK SK M KR ER C) : OracleImpl (pairSpec Unit PK M (Option C)) where
  stateType := PK × Bool
  initialState := (ComputableSample.uniformDist KR).map (fun kr => ((E.keygen kr).1, false))
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr _  =>
      if st.2 then Dist.pure (none, st)
      else (ComputableSample.uniformDist C).map (fun c => (some c, (st.1, true)))

/-- **One-Time Uniform Ciphertexts (`OneTimeUniformCiphertextsPub`)** game (valid for `.top`
queries because the oracle enforces the 1-challenge cap in state!). -/
def OneTimeUniformCiphertextsPub {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER] [ComputableSample C]
    (E : PubEnc PK SK M KR ER C) : IndGame (pairSpec Unit PK M (Option C)) where
  left  := E.otucPubReal
  right := E.otucPubIdeal

/-- **One-Time Secrecy (`OneTimeSecrecy`)** oracle for public-key encryption:
exposes `getPK : Unit → PK` and a 1-shot Left-or-Right challenge `M × M → Option C`. -/
def PubEnc.otsOracle {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (b : Bool) :
    OracleImpl (pairSpec Unit PK (M × M) (Option C)) where
  stateType := PK × Bool
  initialState := (ComputableSample.uniformDist KR).map (fun kr => ((E.keygen kr).1, false))
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr p  =>
      if st.2 then Dist.pure (none, st)
      else
        let m := if b then p.2 else p.1
        (ComputableSample.uniformDist ER).map (fun r => (some (E.enc st.1 m r), (st.1, true)))

/-- **One-Time Secrecy (`OneTimeSecrecy`)** game for public-key encryption. -/
def OneTimeSecrecy {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) : IndGame (pairSpec Unit PK (M × M) (Option C)) where
  left  := E.otsOracle false
  right := E.otsOracle true

/-- **Multi-Message IND-CPA (`IndCpaPub`)** oracle for public-key encryption:
exposes `getPK : Unit → PK` and an unbounded Left-or-Right encryption oracle `M × M → C`. -/
def PubEnc.indCpaPubOracle {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (b : Bool) : OracleImpl (PubLoRSpec PK M C) where
  stateType := PK
  initialState := (ComputableSample.uniformDist KR).map (fun kr => (E.keygen kr).1)
  queries q pk :=
    match q with
    | .inl () => Dist.pure (pk, pk)
    | .inr p  =>
      let m := if b then p.2 else p.1
      (ComputableSample.uniformDist ER).map (fun r => (E.enc pk m r, pk))

/-- **Multi-Message IND-CPA (`IndCpaPub`)** game for public-key encryption. -/
def IndCpaPub {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) : IndGame (PubLoRSpec PK M C) where
  left  := E.indCpaPubOracle false
  right := E.indCpaPubOracle true

end ConstructiveReductions.Examples
