import ConstructiveReductions.Semantics.HCoeff

/-!
# Finite Counting, Uniform Sampling, and Birthday-Sum Lemmas (`Semantics.Counting`)

Centralizes reusable finite-probability and combinatorial lemmas shared across
statistical coupling (`StatisticalCoupling` / `IndexedStatisticalCoupling`) and
Patarin H-Coefficients (`HCoeffSpec`) proofs:

- Scaling and constant bounds for `Dist.expect` (`Dist.expect_const_mul`, `Dist.expect_le_const`).
- Exact point-mass probability and list-collision union bounds for any `ComputableSample` type
  (`ComputableSample.uniformDist_eq_prob`, `ComputableSample.uniformDist_mem_le`) and
  `BitVec n` (`Dist.uniformBitVec_eq_prob`, `Dist.uniformBitVec_mem_le`).
- One-time-pad XOR invariance (`Dist.uniformBitVec_xor_left`, `Dist.uniformBitVec_xor_right`).
- Duplicate detection (`hasDup`) and list-permutation invariance (`hasDup_cons_append`).
- Exact rational birthday-sum identities (`sumRat_range_nat`, `sumRat_birthday`).
-/

namespace ConstructiveReductions

/-! ### Expectation Algebra Helpers -/

/-- Linearity of scalar multiplication under `Dist.expect`. -/
theorem Dist.expect_const_mul {α : Type} (d : Dist α) (c : Rat) (f : α → Rat) :
    d.expect (fun x => c * f x) = c * d.expect f := by
  rcases d.isFiniteDist with ⟨entries, _, _, hexp⟩
  rw [hexp, hexp]
  unfold rawExpect
  have h : ∀ l : List (α × Rat),
      sumRat (l.map fun p => p.2 * (c * f p.1)) = c * sumRat (l.map fun p => p.2 * f p.1) := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, sumRat_cons, ih]; grind
  exact h entries

/-- If `f x ≤ c` pointwise, then `d.expect f ≤ c`. -/
theorem Dist.expect_le_const {α : Type} (d : Dist α) (f : α → Rat) (c : Rat)
    (h : ∀ x, f x ≤ c) : d.expect f ≤ c := by
  have hm := Dist.expect_mono d f (fun _ => c) h
  rwa [Dist.expect_const] at hm

/-- Mapping a constant function over any distribution yields `Dist.pure`. -/
theorem Dist.map_const {α β : Type} (d : Dist α) (b : β) :
    d.map (fun _ => b) = Dist.pure b :=
  Dist.bind_const d (Dist.pure b)

/-! ### Uniform Point-Mass & List-Collision Bounds -/

/-- Helper: summing the indicator of a unique element `x` over a duplicate-free list containing `x`
equals `1`. -/
theorem sumRat_indicator_nodup {α : Type} [DecidableEq α] (l : List α) (x : α)
    (hnd : l.Nodup) (hmem : x ∈ l) :
    sumRat (l.map fun i => if i = x then (1 : Rat) else 0) = 1 := by
  induction l with
  | nil => cases hmem
  | cons a as ih =>
    rcases List.nodup_cons.mp hnd with ⟨hanot, hndas⟩
    simp only [List.map_cons, sumRat_cons]
    by_cases ha : a = x
    · subst ha
      have hz : sumRat (as.map fun i => if i = a then (1 : Rat) else 0) = 0 := by
        have h0 : (as.map fun i => if i = a then (1 : Rat) else 0) = as.map fun _ => (0 : Rat) := by
          apply List.map_congr_left
          intro j hj
          have hne : j ≠ a := fun h => hanot (h ▸ hj)
          simp [hne]
        rw [h0, sumRat_map_const]; grind
      rw [hz]; simp only [↓reduceIte]; grind
    · have hmemas : x ∈ as := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm ha
        · exact h
      simp only [ha, ↓reduceIte, ih hndas hmemas]; grind

/-- Exact point-mass probability of any fixed element `x : Fin n` under `Dist.uniformFin n hn`. -/
theorem Dist.uniformFin_eq_prob {n : Nat} (hn : 0 < n) (x : Fin n) :
    (Dist.uniformFin n hn).expect (fun i => if i = x then (1 : Rat) else 0) =
    (1 : Rat) / (n : Rat) := by
  rw [Dist.expect_uniformFin, sumRat_indicator_nodup (List.finRange n) x
    (List.nodup_finRange n) (List.mem_finRange x)]

/-- Exact point-mass probability of any fixed element `x : α` under `ComputableSample.uniformDist α`. -/
theorem ComputableSample.uniformDist_eq_prob {α : Type} [DecidableEq α] [s : ComputableSample α]
    (x : α) :
    (ComputableSample.uniformDist α).expect (fun y => if y = x then (1 : Rat) else 0) =
    (1 : Rat) / (s.card : Rat) := by
  unfold ComputableSample.uniformDist
  rw [Dist.expect_map]
  have hcongr : (fun i : Fin s.card => if s.decode i = x then (1 : Rat) else 0) =
      (fun i : Fin s.card => if i = s.encode x then (1 : Rat) else 0) := by
    funext i
    by_cases h : i = s.encode x
    · subst h; simp [s.right_inv]
    · have hne : s.decode i ≠ x := by
        intro heq
        exact h (by rw [← heq, s.left_inv])
      simp [h, hne]
  rw [hcongr]
  exact Dist.uniformFin_eq_prob s.card_pos (s.encode x)

/-- Exact `Dist.pointProb` of any fixed element `x : α` under `ComputableSample.uniformDist α`. -/
theorem ComputableSample.uniformDist_pointProb {α : Type} [DecidableEq α] [s : ComputableSample α]
    (x : α) :
    (ComputableSample.uniformDist α).pointProb x = (1 : Rat) / (s.card : Rat) :=
  ComputableSample.uniformDist_eq_prob x

/-- Union bound: a uniform draw from `α` hits a fixed list `seen` with probability at most
`seen.length / card`. -/
theorem ComputableSample.uniformDist_mem_le {α : Type} [DecidableEq α] [s : ComputableSample α]
    (seen : List α) :
    (ComputableSample.uniformDist α).expect (fun y => if y ∈ seen then (1 : Rat) else 0) ≤
    (seen.length : Rat) / (s.card : Rat) := by
  induction seen with
  | nil =>
    simp only [List.not_mem_nil, ↓reduceIte, Dist.expect_const, List.length_nil]
    rw [Rat.div_def]; grind
  | cons a rest ih =>
    have hpt : ∀ y : α,
        (if y ∈ a :: rest then (1 : Rat) else 0) ≤
        (if y = a then (1 : Rat) else 0) + (if y ∈ rest then (1 : Rat) else 0) := by
      intro y
      by_cases h1 : y = a <;> by_cases h2 : y ∈ rest <;> simp [h1, h2] <;> grind
    have hle := Dist.expect_mono (ComputableSample.uniformDist α) _ _ hpt
    rw [Dist.expect_add, ComputableSample.uniformDist_eq_prob] at hle
    have hcast : ((rest.length + 1 : Nat) : Rat) = (1 : Rat) + (rest.length : Rat) := by grind
    simp only [List.length_cons, hcast]
    rw [Rat.div_def] at ih hle ⊢
    grind

/-- Exact point-mass probability of a fixed `x : BitVec n` under `Dist.uniformBitVec n`. -/
theorem Dist.uniformBitVec_eq_prob (n : Nat) (x : BitVec n) :
    (Dist.uniformBitVec n).expect (fun y => if y = x then (1 : Rat) else 0) =
    (1 : Rat) / ((2 ^ n : Nat) : Rat) :=
  ComputableSample.uniformDist_eq_prob (α := BitVec n) x

/-- Union bound: `Dist.uniformBitVec n` hits a list `seen` with probability `≤ seen.length / 2^n`. -/
theorem Dist.uniformBitVec_mem_le (n : Nat) (seen : List (BitVec n)) :
    (Dist.uniformBitVec n).expect (fun r => if r ∈ seen then (1 : Rat) else 0) ≤
    (seen.length : Rat) / ((2 ^ n : Nat) : Rat) :=
  ComputableSample.uniformDist_mem_le (α := BitVec n) seen

/-! ### BitVec XOR One-Time-Pad Invariance -/

/-- Left-XOR by any fixed `m : BitVec n` preserves `Dist.uniformBitVec n`. -/
theorem Dist.uniformBitVec_xor_left (n : Nat) (m : BitVec n) :
    (Dist.uniformBitVec n).map (fun r => m ^^^ r) = Dist.uniformBitVec n := by
  change (ComputableSample.uniformDist (BitVec n)).map (fun r => m ^^^ r) =
    ComputableSample.uniformDist (BitVec n)
  apply ComputableSample.uniformDist_map_bijective (fun r => m ^^^ r)
  · intro x y hxy
    have h1 := congrArg (fun v => m ^^^ v) hxy
    rw [← BitVec.xor_assoc, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor, BitVec.zero_xor] at h1
    exact h1
  · intro y
    exact ⟨m ^^^ y, by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]⟩

/-- Right-XOR by any fixed `m : BitVec n` preserves `Dist.uniformBitVec n`. -/
theorem Dist.uniformBitVec_xor_right (n : Nat) (m : BitVec n) :
    (Dist.uniformBitVec n).map (fun r => r ^^^ m) = Dist.uniformBitVec n := by
  have hfn : (fun r : BitVec n => r ^^^ m) = (fun r => m ^^^ r) := by
    funext r; exact BitVec.xor_comm r m
  rw [hfn]
  exact Dist.uniformBitVec_xor_left n m

/-! ### Duplicate Detection on Lists -/

/-- Decidable Boolean check whether a list contains any repeated element. -/
def hasDup {α : Type} [DecidableEq α] : List α → Bool
  | [] => false
  | x :: xs => decide (x ∈ xs) || hasDup xs

@[simp] theorem hasDup_nil {α : Type} [DecidableEq α] : hasDup ([] : List α) = false := rfl

@[simp] theorem hasDup_cons {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    hasDup (x :: xs) = (decide (x ∈ xs) || hasDup xs) := rfl

/-- Moving an element `r` across a prefix `l` preserves `hasDup`. -/
theorem hasDup_cons_append {α : Type} [DecidableEq α] (r : α) (l seen : List α) :
    hasDup ((r :: l) ++ seen) = hasDup (l ++ r :: seen) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.cons_append, hasDup]
    have h1 : decide (r ∈ a :: (as ++ seen)) = (decide (r = a) || decide (r ∈ as ++ seen)) := by
      by_cases h : r = a <;> simp [h]
    have h2 : decide (a ∈ as ++ r :: seen) = (decide (a = r) || decide (a ∈ as ++ seen)) := by
      by_cases h : a = r <;> simp [h, List.mem_append, List.mem_cons]
    have hsym : decide (r = a) = decide (a = r) := by
      by_cases h : r = a <;> simp [h, Ne.symm]
    have hih' : hasDup (as ++ r :: seen) = (decide (r ∈ as ++ seen) || hasDup (as ++ seen)) := by
      rw [← ih]; rfl
    rw [hih', h1, h2, hsym]
    cases decide (a = r) <;> cases decide (r ∈ as ++ seen) <;>
      cases decide (a ∈ as ++ seen) <;> cases hasDup (as ++ seen) <;> rfl

/-! ### Exact Birthday Sums -/

/-- Closed-form triangular sum `∑_{k=0}^{q-1} k = q * (q - 1) / 2` in `Rat`. -/
theorem sumRat_range_nat (q : Nat) :
    sumRat ((List.range q).map fun k : Nat => (k : Rat)) =
    ((q * (q - 1) / 2 : Nat) : Rat) := by
  induction q with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, sumRat_append, ih]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil]
    have hnat : m * (m - 1) / 2 + m = (m + 1) * m / 2 := by
      cases m with
      | zero => decide
      | succ k =>
        have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
        rw [hsub]
        have h2 : (k + 1) * k + 2 * (k + 1) = (k + 2) * (k + 1) := by
          rw [Nat.mul_comm (k + 1) k, ← Nat.add_mul, Nat.add_comm]
        have hdiv : ((k + 1) * k + 2 * (k + 1)) / 2 = (k + 1) * k / 2 + (k + 1) := by
          rw [Nat.add_mul_div_left _ _ (by omega)]
        rw [← hdiv, h2]
    have hcast : ((m * (m - 1) / 2 : Nat) : Rat) + (m : Rat) = (((m + 1) * m / 2 : Nat) : Rat) := by
      have hc := congrArg (fun n : Nat => (n : Rat)) hnat
      simpa using hc
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    grind

/-- Exact rational birthday sum `∑_{k=0}^{q-1} (k / den) = (q * (q - 1) / 2) / den`. -/
theorem sumRat_birthday (q : Nat) (den : Rat) :
    sumRat ((List.range q).map fun k : Nat => (k : Rat) / den) =
    ((q * (q - 1) / 2 : Nat) : Rat) / den := by
  have h1 : ((List.range q).map fun k : Nat => (k : Rat) / den) =
      ((List.range q).map fun k : Nat => (k : Rat) * den⁻¹) := by
    apply List.map_congr_left
    intro k _
    exact Rat.div_def (k : Rat) den
  rw [h1, sumRat_map_mul_right, sumRat_range_nat, ← Rat.div_def]

end ConstructiveReductions
