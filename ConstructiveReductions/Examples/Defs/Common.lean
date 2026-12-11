import ConstructiveReductions.Tactic.GameHopping

/-!
# Common Oracle-Specification & BitVec Helpers for Case Studies

Provides standard 1-oracle (`singleSpec`) and 2-oracle (`pairSpec`) specifications and
`BitVec` splitting helpers. (Semantic evaluation and soundness simplification lemmas are
provided globally by `ConstructiveReductions.Tactic.SimpAttrs`.)
-/

namespace ConstructiveReductions

/-- Oracle specification with a single family of queries `Q` returning `R`. -/
abbrev singleSpec (Q R : Type) : OracleSpec Q := fun _ => R

/-- Oracle specification with two query interfaces: left (`Q₁ → R₁`) and right (`Q₂ → R₂`). -/
abbrev pairSpec (Q₁ R₁ Q₂ R₂ : Type) : OracleSpec (Q₁ ⊕ Q₂)
  | .inl _ => R₁
  | .inr _ => R₂

/-- Helper: splitting a `BitVec (m + n)` into `(high : BitVec m, low : BitVec n)`. -/
def bitVecSplit {m n : Nat} (v : BitVec (m + n)) : BitVec m × BitVec n :=
  (BitVec.ofNat m (v.toNat / 2 ^ n), BitVec.ofNat n (v.toNat % 2 ^ n))

/-- `bitVecSplit` is the exact inverse of `BitVec.append`. -/
theorem bitVecSplit_append {m n : Nat} (a : BitVec m) (b : BitVec n) :
    bitVecSplit (a ++ b) = (a, b) := by
  unfold bitVecSplit
  have hshift : a.toNat <<< n = a.toNat * 2 ^ n := Nat.shiftLeft_eq _ _
  have hadd : (a ++ b).toNat = a.toNat * 2 ^ n + b.toNat := by
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, hshift]
  apply Prod.ext
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hadd, Nat.add_comm, Nat.mul_comm,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt b.isLt,
        Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, hadd, Nat.add_comm, Nat.mul_comm,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt b.isLt, Nat.mod_eq_of_lt b.isLt]

/-- `BitVec.append` is the exact inverse of `bitVecSplit`. -/
theorem bitVecAppend_split {m n : Nat} (v : BitVec (m + n)) :
    (bitVecSplit v).1 ++ (bitVecSplit v).2 = v := by
  unfold bitVecSplit
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hlt : v.toNat / 2 ^ n < 2 ^ m := by
    have hv := v.isLt
    rw [Nat.pow_add, Nat.mul_comm] at hv
    exact Nat.div_lt_of_lt_mul hv
  have hmodlt : v.toNat % 2 ^ n < 2 ^ n := Nat.mod_lt _ (Nat.two_pow_pos n)
  rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hmodlt,
      ← Nat.shiftLeft_add_eq_or_of_lt hmodlt, Nat.shiftLeft_eq, Nat.mul_comm, Nat.div_add_mod]

/-- Sampling a uniform `BitVec (m + n)` and splitting gives two independent uniform `BitVec`s! -/
theorem uniformBitVec_map_split (m n : Nat) :
    (Dist.uniformBitVec (m + n)).map bitVecSplit =
    (Dist.uniformBitVec m).bind (fun a => (Dist.uniformBitVec n).map (fun b => (a, b))) := by
  rw [← Dist.uniformBitVec_append m n, Dist.map_bind]
  apply congrArg (Dist.bind (Dist.uniformBitVec m))
  funext a
  rw [Dist.map_map]
  apply congrArg (Dist.map · (Dist.uniformBitVec n))
  funext b
  exact bitVecSplit_append a b

end ConstructiveReductions
