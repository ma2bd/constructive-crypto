import ConstructiveReductions.Comp.Comp
import ConstructiveReductions.Comp.Dist

/-!
# Explicit Computable Randomness (`RandOp`, `ComputableSample`)

All randomized syntax in `ConstructiveReductions` uses `RandOp.uniformFin n hn`,
keeping programs 100% computable and executable via a standard PRNG (`StdGen`),
while interpreting identically to exact uniform `Dist (Fin n)` in denotational semantics.
-/

namespace ConstructiveReductions

/-- Primitive discrete randomness operations allowed in computable programs. -/
inductive RandOp : Type where
  /-- Sample uniformly from `Fin n` (requires `0 < n`). -/
  | uniformFin (n : Nat) (hn : 0 < n) : RandOp

/-- Oracle specification for primitive randomness. -/
def RandSpec : OracleSpec RandOp
  | .uniformFin n _ => Fin n

/-- Denotational semantics of `RandOp` into exact rational `Dist`. -/
def RandSpec.toDist : Comp.QueryImpl RandSpec Dist
  | .uniformFin n hn => Dist.uniformFin n hn

/-- Executable PRNG semantics of `RandOp` into `StateM StdGen`. -/
def RandSpec.toStdGen : Comp.QueryImpl RandSpec (StateM StdGen)
  | .uniformFin n hn => fun gen =>
    let (v, gen') := randNat gen 0 (n - 1)
    (⟨v % n, Nat.mod_lt v hn⟩, gen')

/-- Computable uniform sampling interface for finite types (avoids noncomputable `Fintype.equivFin`). -/
class ComputableSample (α : Type) where
  /-- Cardinality of the finite type `α`. -/
  card      : Nat
  /-- Witness that `α` is non-empty (`0 < card`). -/
  card_pos  : 0 < card
  /-- Decoding bijection from `Fin card` to `α`. -/
  decode    : Fin card → α
  /-- Encoding bijection from `α` to `Fin card`. -/
  encode    : α → Fin card
  /-- Left inverse: `encode (decode i) = i`. -/
  left_inv  : ∀ i : Fin card, encode (decode i) = i
  /-- Right inverse: `decode (encode a) = a`. -/
  right_inv : ∀ a : α, decode (encode a) = a

namespace ComputableSample

/-- Semantic uniform distribution induced by a `ComputableSample` instance. -/
def uniformDist (α : Type) [s : ComputableSample α] : Dist α :=
  (Dist.uniformFin s.card s.card_pos).map s.decode

/-- Bijection invariance of `uniformDist` for any `ComputableSample` type. -/
theorem uniformDist_map_bijective {α : Type} [s : ComputableSample α]
    (e : α → α) (hinj : ∀ x y, e x = e y → x = y) (hsurj : ∀ y, ∃ x, e x = y) :
    (uniformDist α).map e = uniformDist α := by
  unfold uniformDist
  rw [Dist.map_map]
  let eFin : Fin s.card → Fin s.card := fun i => s.encode (e (s.decode i))
  have heq : (fun a : Fin s.card => e (s.decode a)) = (fun a => s.decode (eFin a)) := by
    funext i
    exact (s.right_inv (e (s.decode i))).symm
  rw [heq, ← Dist.map_map]
  congr 1
  apply Dist.uniformFin_map_bijective s.card_pos eFin
  · intro x y hxy
    have h1 := congrArg s.decode hxy
    simp only [eFin, s.right_inv] at h1
    have h2 := hinj _ _ h1
    have h3 := congrArg s.encode h2
    simpa [s.left_inv] using h3
  · intro y
    rcases hsurj (s.decode y) with ⟨x, hx⟩
    refine ⟨s.encode x, ?_⟩
    simp only [eFin, s.right_inv, hx, s.left_inv]

instance : ComputableSample Bool where
  card := 2
  card_pos := Nat.zero_lt_succ 1
  decode i := i.val == 1
  encode b := if b then ⟨1, Nat.lt_succ_self 1⟩ else ⟨0, Nat.zero_lt_succ 1⟩
  left_inv i := by
    rcases i with ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
  right_inv b := by cases b <;> rfl

instance (n : Nat) : ComputableSample (Fin (n + 1)) where
  card := n + 1
  card_pos := Nat.succ_pos n
  decode := id
  encode := id
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : Nat) : ComputableSample (BitVec k) where
  card := 2 ^ k
  card_pos := Nat.two_pow_pos k
  decode := BitVec.ofFin
  encode := BitVec.toFin
  left_inv i := by simp
  right_inv x := by simp

instance (α β : Type) [sa : ComputableSample α] [sb : ComputableSample β] :
    ComputableSample (α × β) where
  card := sa.card * sb.card
  card_pos := Nat.mul_pos sa.card_pos sb.card_pos
  decode k :=
    (sa.decode ⟨k.val / sb.card,
        Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm sa.card sb.card))⟩,
     sb.decode ⟨k.val % sb.card, Nat.mod_lt k.val sb.card_pos⟩)
  encode p :=
    let i := sa.encode p.1
    let j := sb.encode p.2
    ⟨i.val * sb.card + j.val, by
      have hi : i.val + 1 ≤ sa.card := i.isLt
      have hj : j.val < sb.card := j.isLt
      have hmul : (i.val + 1) * sb.card ≤ sa.card * sb.card := Nat.mul_le_mul_right sb.card hi
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj (i.val * sb.card)) hmul⟩
  left_inv k := by
    apply Fin.ext
    dsimp
    rw [sa.left_inv, sb.left_inv]
    dsimp
    have h := Nat.div_add_mod k.val sb.card
    rw [Nat.mul_comm] at h
    exact h
  right_inv p := by
    rcases p with ⟨a, b⟩
    dsimp
    have hdiv : ((sa.encode a).val * sb.card + (sb.encode b).val) / sb.card = (sa.encode a).val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ sb.card_pos,
          Nat.div_eq_of_lt (sb.encode b).isLt, Nat.zero_add]
    have hmod : ((sa.encode a).val * sb.card + (sb.encode b).val) % sb.card = (sb.encode b).val := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (sb.encode b).isLt]
    apply Prod.ext
    · have h1 : ∀ h, sa.decode ⟨((sa.encode a).val * sb.card + (sb.encode b).val) / sb.card, h⟩ = a := by
        intro h
        have hfin : (⟨((sa.encode a).val * sb.card + (sb.encode b).val) / sb.card, h⟩ : Fin sa.card) =
            sa.encode a := Fin.ext hdiv
        rw [hfin, sa.right_inv]
      exact h1 _
    · have h2 : ∀ h, sb.decode ⟨((sa.encode a).val * sb.card + (sb.encode b).val) % sb.card, h⟩ = b := by
        intro h
        have hfin : (⟨((sa.encode a).val * sb.card + (sb.encode b).val) % sb.card, h⟩ : Fin sb.card) =
            sb.encode b := Fin.ext hmod
        rw [hfin, sb.right_inv]
      exact h2 _

/-- `uniformDist (BitVec k)` agrees definitionally with `Dist.uniformBitVec k`. -/
theorem uniformDist_bitVec (k : Nat) : uniformDist (BitVec k) = Dist.uniformBitVec k := rfl

/-- `uniformDist (α × β)` factors as independent uniform draws of `α` and `β`. -/
theorem uniformDist_prod (α β : Type) [sa : ComputableSample α] [sb : ComputableSample β] :
    uniformDist (α × β) =
      (uniformDist α).bind (fun a => (uniformDist β).map (fun b => (a, b))) := by
  unfold uniformDist
  have hsplit := Dist.uniformFin_mul_split sa.card_pos sb.card_pos
  have h1 : (Dist.uniformFin (sa.card * sb.card) (Nat.mul_pos sa.card_pos sb.card_pos)).map
      (ComputableSample.decode (α := α × β)) =
      ((Dist.uniformFin (sa.card * sb.card) (Nat.mul_pos sa.card_pos sb.card_pos)).map
        (fun k => ((⟨k.val / sb.card,
            Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm sa.card sb.card))⟩ : Fin sa.card),
           (⟨k.val % sb.card, Nat.mod_lt k.val sb.card_pos⟩ : Fin sb.card)))).map
        (fun p => (sa.decode p.1, sb.decode p.2)) := by
    rw [Dist.map_map]; rfl
  change (Dist.uniformFin (sa.card * sb.card) (Nat.mul_pos sa.card_pos sb.card_pos)).map
      (ComputableSample.decode (α := α × β)) = _
  rw [h1, hsplit]
  simp [Dist.map_bind, Dist.bind_map, Dist.map_map]

end ComputableSample

end ConstructiveReductions
