/-!
# Extended Natural Numbers (`ENat`)

Lightweight extended natural numbers (`Nat ∪ {∞}`) used to represent query bounds
(`ofNat q` for `q`-query-bounded adversaries and `top` for unbounded adversaries).
-/

namespace ConstructiveReductions

/-- Extended natural numbers: either a finite bound `ofNat n` or unbounded `top`. -/
inductive ENat : Type where
  /-- Finite natural-number bound. -/
  | ofNat (n : Nat) : ENat
  /-- Unbounded (`∞`). -/
  | top : ENat
  deriving DecidableEq, Repr

namespace ENat

instance : Coe Nat ENat := ⟨ENat.ofNat⟩
instance : OfNat ENat n := ⟨ENat.ofNat n⟩

/-- Addition on `ENat`, with `top` absorbing. -/
def add : ENat → ENat → ENat
  | .ofNat a, .ofNat b => .ofNat (a + b)
  | _, _ => .top

/-- Multiplication on `ENat`, with `0 * top = 0` and `(n+1) * top = top`. -/
def mul : ENat → ENat → ENat
  | .ofNat 0, _ => .ofNat 0
  | _, .ofNat 0 => .ofNat 0
  | .ofNat a, .ofNat b => .ofNat (a * b)
  | _, _ => .top

/-- Ordering on `ENat`: `ofNat a ≤ ofNat b` iff `a ≤ b`, and every element is `≤ top`. -/
inductive le : ENat → ENat → Prop where
  | ofNat {a b : Nat} (h : a ≤ b) : le (.ofNat a) (.ofNat b)
  | top (x : ENat) : le x .top

instance : Add ENat := ⟨ENat.add⟩
instance : Mul ENat := ⟨ENat.mul⟩
instance : LE ENat := ⟨ENat.le⟩

@[simp] theorem add_ofNat (a b : Nat) : (ENat.ofNat a) + (ENat.ofNat b) = ENat.ofNat (a + b) := rfl
@[simp] theorem add_top (x : ENat) : x + ENat.top = ENat.top := by cases x <;> rfl
@[simp] theorem top_add (x : ENat) : ENat.top + x = ENat.top := by cases x <;> rfl
@[simp] theorem add_zero (x : ENat) : x + (0 : ENat) = x := by cases x <;> rfl
@[simp] theorem zero_add (x : ENat) : (0 : ENat) + x = x := by
  cases x with
  | ofNat n => exact congrArg ENat.ofNat (Nat.zero_add n)
  | top => rfl

theorem add_assoc (a b c : ENat) : (a + b) + c = a + (b + c) := by
  cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg ENat.ofNat (Nat.add_assoc _ _ _)

theorem add_comm (a b : ENat) : a + b = b + a := by
  cases a <;> cases b <;> first | rfl | exact congrArg ENat.ofNat (Nat.add_comm _ _)

@[simp] theorem mul_ofNat (a b : Nat) : (ENat.ofNat a) * (ENat.ofNat b) = ENat.ofNat (a * b) := by
  cases a with
  | zero => exact congrArg ENat.ofNat (Nat.zero_mul b).symm
  | succ a =>
    cases b with
    | zero => exact congrArg ENat.ofNat (Nat.mul_zero (a + 1)).symm
    | succ b => rfl

@[simp] theorem le_top (x : ENat) : x ≤ ENat.top := ENat.le.top x

theorem le_refl (x : ENat) : x ≤ x := by
  cases x with
  | ofNat n => exact ENat.le.ofNat (Nat.le_refl n)
  | top => exact ENat.le.top .top

theorem le_trans {a b c : ENat} (h₁ : a ≤ b) (h₂ : b ≤ c) : a ≤ c := by
  cases h₁ with
  | ofNat hab =>
    cases h₂ with
    | ofNat hbc => exact ENat.le.ofNat (Nat.le_trans hab hbc)
    | top => exact ENat.le.top _
  | top =>
    cases h₂ with
    | top => exact ENat.le.top _

theorem ofNat_le_ofNat {a b : Nat} : (ENat.ofNat a ≤ ENat.ofNat b) ↔ a ≤ b := by
  constructor
  · intro h; cases h with | ofNat h => exact h
  · exact ENat.le.ofNat

theorem add_le_add {a b c d : ENat} (h₁ : a ≤ b) (h₂ : c ≤ d) : a + c ≤ b + d := by
  cases h₁ <;> cases h₂
  · exact ENat.le.ofNat (Nat.add_le_add ‹_› ‹_›)
  · exact ENat.le.top _
  · exact ENat.le.top _
  · exact ENat.le.top _

theorem le_add_right (a b : ENat) : a ≤ a + b := by
  cases a <;> cases b
  · exact ENat.le.ofNat (Nat.le_add_right _ _)
  · exact ENat.le.top _
  · exact ENat.le.top _
  · exact ENat.le.top _

theorem mul_le_mul_left (k : Nat) {a b : ENat} (h : a ≤ b) :
    (ENat.ofNat k) * a ≤ (ENat.ofNat k) * b := by
  cases k with
  | zero =>
    cases a <;> cases b <;> exact ENat.le_refl _
  | succ k =>
    cases h with
    | ofNat hab =>
      rw [mul_ofNat, mul_ofNat]
      exact ENat.le.ofNat (Nat.mul_le_mul_left (k + 1) hab)
    | top =>
      cases a with
      | ofNat n =>
        cases n with
        | zero => exact ENat.le.top _
        | succ m => exact ENat.le.top _
      | top => exact ENat.le.top _

end ENat

end ConstructiveReductions
