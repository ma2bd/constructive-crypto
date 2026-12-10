/-!
# Exact Finite Rational Probability Distributions (`Dist`)

`Dist α` models a finite-support rational probability distribution over an arbitrary
type `α`, represented extensionally by its linear expectation functional
`expect : (α → Rat) → Rat` together with a `Prop`-level witness of finite nonnegative
normalized support.

Key properties:
- **Zero `Classical.choice`**, zero Mathlib dependencies, zero `DecidableEq α` requirement.
- All three monad laws (`pure_bind`, `bind_pure`, `bind_assoc`) hold definitionally (`rfl`).
- Extensional equality (`Dist.ext`), commutativity (`Dist.bind_comm`), support congruence
  (`Dist.bind_congr_support`), bijection invariance of `uniformFin`, and `BitVec` splitting
  are all proved constructively over Lean 4's built-in `Rat`.
-/

namespace ConstructiveReductions

/-- Helper: `0 ≤ a⁻¹` when `0 ≤ a` in `Rat`. -/
theorem rat_inv_nonneg {a : Rat} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by
  by_cases h0 : a = 0
  · subst h0; rw [Rat.inv_zero]; grind
  · by_cases hlt : 0 ≤ a⁻¹
    · exact hlt
    · exfalso
      have hneg : 0 ≤ -a⁻¹ := by grind
      have hmul : 0 ≤ a * (-a⁻¹) := Rat.mul_nonneg ha hneg
      have h1 : a * a⁻¹ = 1 := Rat.mul_inv_cancel a h0
      have hneg1 : a * (-a⁻¹) = -1 := by grind
      rw [hneg1] at hmul
      grind

/-- Helper: `0 ≤ a / b` when `0 ≤ a` and `0 ≤ b` in `Rat`. -/
theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg ha (rat_inv_nonneg hb)

/-- Helper: `(n : Rat) ≠ 0` for `0 < n`. -/
theorem rat_natCast_ne_zero {n : Nat} (hn : 0 < n) : (n : Rat) ≠ 0 := by
  intro h
  have hle : (1 : Rat) ≤ (n : Rat) := (Rat.natCast_le_natCast (a := 1) (b := n)).mpr hn
  rw [h] at hle
  exact absurd hle (by decide)

/-- Helper: `0 ≤ (n : Rat)` for all `n : Nat`. -/
theorem rat_natCast_nonneg (n : Nat) : (0 : Rat) ≤ (n : Rat) :=
  (Rat.natCast_le_natCast (a := 0) (b := n)).mpr (Nat.zero_le n)

/-- Helper: `a * (x / a) = x` when `a ≠ 0`. -/
theorem rat_mul_div_cancel {a x : Rat} (ha : a ≠ 0) : a * (x / a) = x := by
  rw [Rat.div_def]
  have h1 : a * (x * a⁻¹) = x * (a * a⁻¹) := by grind
  rw [h1, Rat.mul_inv_cancel a ha]
  grind

/-- Helper: `a * (1 / a) = 1` when `a ≠ 0`. -/
theorem rat_mul_one_div {a : Rat} (ha : a ≠ 0) : a * (1 / a) = 1 :=
  rat_mul_div_cancel ha

/-- Helper: `x / b / a = x / (a * b)` in `Rat`. -/
theorem rat_div_div (x a b : Rat) : x / b / a = x / (a * b) := by
  by_cases ha : a = 0
  · subst ha; simp [Rat.div_def]
  · by_cases hb : b = 0
    · subst hb; simp [Rat.div_def]
    · have hab : a * b ≠ 0 := by
        intro h
        have h1 : a * b * b⁻¹ = 0 := by rw [h]; grind
        have h2 : a * (b * b⁻¹) = 0 := by grind
        rw [Rat.mul_inv_cancel b hb] at h2
        exact ha (by grind)
      have hmul : (a * b) * (x / b / a) = (a * b) * (x / (a * b)) := by
        rw [rat_mul_div_cancel hab]
        have h3 : (a * b) * (x / b / a) = b * (a * (x / b / a)) := by grind
        rw [h3, rat_mul_div_cancel ha, rat_mul_div_cancel hb]
      have h4 := congrArg (fun y => (a * b)⁻¹ * y) hmul
      have hL : (a * b)⁻¹ * ((a * b) * (x / b / a)) = ((a * b) * (a * b)⁻¹) * (x / b / a) := by grind
      have hR : (a * b)⁻¹ * ((a * b) * (x / (a * b))) = ((a * b) * (a * b)⁻¹) * (x / (a * b)) := by grind
      rw [hL, hR, Rat.mul_inv_cancel (a * b) hab] at h4
      grind

/-- Helper: `a * b = 0 → a ≠ 0 → b = 0` in `Rat`. -/
theorem rat_eq_zero_of_mul_eq_zero {a b : Rat} (h : a * b = 0) (ha : a ≠ 0) : b = 0 := by
  have h1 := congrArg (fun y => a⁻¹ * y) h
  have h2 : a⁻¹ * (a * b) = (a * a⁻¹) * b := by grind
  rw [h2, Rat.mul_inv_cancel a ha] at h1
  grind

/-- Helper: `Rat.abs` is nonnegative. -/
theorem rat_abs_nonneg (x : Rat) : 0 ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

/-- Helper: `x ≤ x.abs`. -/
theorem rat_le_abs (x : Rat) : x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

/-- Helper: `-x ≤ x.abs`. -/
theorem rat_neg_le_abs (x : Rat) : -x ≤ x.abs := by
  unfold Rat.abs
  split <;> grind

/-- Helper: `x.abs ≤ c ↔ x ≤ c ∧ -x ≤ c`. -/
theorem rat_abs_le_iff {x c : Rat} : x.abs ≤ c ↔ x ≤ c ∧ -x ≤ c := by
  unfold Rat.abs
  split <;> constructor <;> intro h <;> grind

/-- Helper: triangle inequality for `Rat.abs`. -/
theorem rat_abs_add_le (x y : Rat) : (x + y).abs ≤ x.abs + y.abs := by
  rw [rat_abs_le_iff]
  have hx1 := rat_le_abs x; have hx2 := rat_neg_le_abs x
  have hy1 := rat_le_abs y; have hy2 := rat_neg_le_abs y
  grind

/-- Helper: `(-x).abs = x.abs`. -/
theorem rat_abs_neg (x : Rat) : (-x).abs = x.abs := by
  unfold Rat.abs
  split <;> split <;> grind

/-- Helper: `(c * x).abs = c * x.abs` for `0 ≤ c`. -/
theorem rat_abs_mul_nonneg {c : Rat} (hc : 0 ≤ c) (x : Rat) : (c * x).abs = c * x.abs := by
  by_cases hx : 0 ≤ x
  · have hcx : 0 ≤ c * x := Rat.mul_nonneg hc hx
    unfold Rat.abs
    split <;> grind
  · have hnx : 0 ≤ -x := by grind
    have hncx : 0 ≤ c * (-x) := Rat.mul_nonneg hc hnx
    unfold Rat.abs
    split <;> grind

/-- Helper: `(l.map f).Nodup` when `f` is injective and `l.Nodup`. -/
theorem list_nodup_map {α : Type u} {β : Type v} {f : α → β} {l : List α}
    (hf : ∀ x y, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup := by
  rw [List.Nodup, List.pairwise_map]
  exact hl.imp (fun hne heq => hne (hf _ _ heq))

/-- Helper: `(l.flatMap f).Nodup` when each `f a` is `Nodup` and distinct elements of `l` have disjoint images. -/
theorem list_nodup_flatMap {α : Type u} {β : Type v} {f : α → List β} {l : List α}
    (hl : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x ∈ f a, x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons]
    have hcons := List.nodup_cons.mp hl
    refine List.nodup_append.mpr ⟨hf a (by simp), ?_, ?_⟩
    · exact ih hcons.2
        (fun b hb => hf b (by simp [hb]))
        (fun x hx y hy hne => hdisj x (by simp [hx]) y (by simp [hy]) hne)
    · intro x hx y hy hEq
      subst hEq
      rcases List.mem_flatMap.mp hy with ⟨b, hb, hxb⟩
      have hne : a ≠ b := fun h => hcons.1 (h ▸ hb)
      exact hdisj a (by simp) b (by simp [hb]) hne x hx hxb

/-- Sum of a list of rational numbers (right fold for definitional cons unfolding). -/
def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

@[simp] theorem sumRat_nil : sumRat [] = 0 := rfl
@[simp] theorem sumRat_cons (x : Rat) (xs : List Rat) : sumRat (x :: xs) = x + sumRat xs := rfl

theorem sumRat_append (xs ys : List Rat) : sumRat (xs ++ ys) = sumRat xs + sumRat ys := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih => simp [ih]; grind

theorem sumRat_map_add {α : Type u} (l : List α) (f g : α → Rat) :
    sumRat (l.map fun x => f x + g x) = sumRat (l.map f) + sumRat (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons x xs ih => simp [ih]; grind

theorem sumRat_map_sub {α : Type u} (l : List α) (f g : α → Rat) :
    sumRat (l.map fun x => f x - g x) = sumRat (l.map f) - sumRat (l.map g) := by
  induction l with
  | nil => simp; grind
  | cons x xs ih => simp [ih]; grind

theorem sumRat_map_mul_left {α : Type u} (c : Rat) (l : List α) (f : α → Rat) :
    sumRat (l.map fun x => c * f x) = c * sumRat (l.map f) := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

theorem sumRat_map_mul_right {α : Type u} (c : Rat) (l : List α) (f : α → Rat) :
    sumRat (l.map fun x => f x * c) = sumRat (l.map f) * c := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; grind

theorem sumRat_map_const {α : Type u} (l : List α) (c : Rat) :
    sumRat (l.map fun _ => c) = (l.length : Rat) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, sumRat_cons, ih, List.length_cons]
    have hcast : ((xs.length + 1 : Nat) : Rat) = (xs.length : Rat) + 1 := by grind
    rw [hcast]
    grind

theorem sumRat_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ sumRat l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [sumRat_cons]
    have hx : 0 ≤ x := h x (by simp)
    have hxs : 0 ≤ sumRat xs := ih (fun y hy => h y (by simp [hy]))
    grind

theorem sumRat_le_sumRat {α : Type u} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x ≤ g x) : sumRat (l.map f) ≤ sumRat (l.map g) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, sumRat_cons]
    have hx : f x ≤ g x := h x (by simp)
    have hxs : sumRat (xs.map f) ≤ sumRat (xs.map g) := ih (fun y hy => h y (by simp [hy]))
    grind

theorem sumRat_abs_le {α : Type u} (l : List α) (f : α → Rat) :
    (sumRat (l.map f)).abs ≤ sumRat (l.map fun x => (f x).abs) := by
  induction l with
  | nil => simp [Rat.abs]
  | cons x xs ih =>
    simp only [List.map_cons, sumRat_cons]
    have h1 := rat_abs_add_le (f x) (sumRat (xs.map f))
    grind

theorem sumRat_eq_zero_of_nonneg {α : Type u} (l : List α) (f : α → Rat)
    (hnn : ∀ x ∈ l, 0 ≤ f x) (hsum : sumRat (l.map f) = 0) :
    ∀ x ∈ l, f x = 0 := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a as ih =>
    simp only [List.map_cons, sumRat_cons] at hsum
    have ha : 0 ≤ f a := hnn a (by simp)
    have has : 0 ≤ sumRat (as.map f) := sumRat_nonneg _ (by
      intro y hy
      rcases List.mem_map.mp hy with ⟨z, hz, rfl⟩
      exact hnn z (by simp [hz]))
    have hfa : f a = 0 := by grind
    have hsum' : sumRat (as.map f) = 0 := by grind
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hfa
    · exact ih (fun z hz => hnn z (by simp [hz])) hsum' x hmem

theorem sumRat_flatMap {α β : Type u} (l : List α) (f : α → List β) (g : β → Rat) :
    sumRat ((l.flatMap f).map g) = sumRat (l.map fun a => sumRat ((f a).map g)) := by
  induction l with
  | nil => simp
  | cons a as ih =>
    simp [List.flatMap_cons, List.map_append, sumRat_append, ih]

theorem sumRat_swap {α : Type u} {β : Type v} (la : List α) (lb : List β) (f : α → β → Rat) :
    sumRat (la.map fun a => sumRat (lb.map fun b => f a b)) =
    sumRat (lb.map fun b => sumRat (la.map fun a => f a b)) := by
  induction la with
  | nil =>
    simp only [List.map_nil, sumRat_nil]
    induction lb with
    | nil => rfl
    | cons b bs ihb => simp only [List.map_cons, sumRat_cons, ← ihb]; grind
  | cons a as iha =>
    simp only [List.map_cons, sumRat_cons, iha]
    rw [← sumRat_map_add]

theorem sumRat_congr {α : Type u} (l : List α) (f g : α → Rat)
    (h : ∀ x ∈ l, f x = g x) : sumRat (l.map f) = sumRat (l.map g) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, sumRat_cons]
    rw [h a (by simp), ih (fun x hx => h x (by simp [hx]))]

/-- Expected value of `f` over a raw weighted support list. -/
def rawExpect {α : Type u} (entries : List (α × Rat)) (f : α → Rat) : Rat :=
  sumRat (entries.map fun p => p.2 * f p.1)

/-- Finite-support rational probability distribution over `α`, represented extensionally
by its expectation functional `expect : (α → Rat) → Rat`. -/
structure Dist (α : Type u) : Type u where
  /-- Expected value of a rational-valued observable `f : α → Rat`. -/
  expect : (α → Rat) → Rat
  /-- Existence of a finite nonnegative normalized support witnessing `expect`. -/
  isFiniteDist : ∃ entries : List (α × Rat),
    (∀ p ∈ entries, 0 ≤ p.2) ∧
    sumRat (entries.map Prod.snd) = 1 ∧
    ∀ f : α → Rat, expect f = rawExpect entries f

namespace Dist

/-- Extensionality for `Dist`: two distributions are equal iff all expectations agree. -/
@[ext] theorem ext {α : Type u} {d₁ d₂ : Dist α}
    (h : ∀ f : α → Rat, d₁.expect f = d₂.expect f) : d₁ = d₂ := by
  cases d₁; cases d₂
  simp only [mk.injEq]
  funext f
  exact h f

/-- Point-mass (Dirac) distribution at `a`. -/
def pure {α : Type u} (a : α) : Dist α where
  expect f := f a
  isFiniteDist := ⟨[(a, 1)],
    fun p hp => by rcases List.mem_singleton.mp hp with rfl; grind,
    by simp; grind,
    fun f => by simp [rawExpect]; grind⟩

/-- Monadic bind (sequencing dependent probabilistic computations). -/
def bind {α : Type u} {β : Type v} (d : Dist α) (g : α → Dist β) : Dist β where
  expect f := d.expect (fun a => (g a).expect f)
  isFiniteDist := by
    rcases d.isFiniteDist with ⟨e₁, hnn₁, hsum₁, hexp₁⟩
    have hbuild : ∀ (l : List (α × Rat)), (∀ p ∈ l, 0 ≤ p.2) →
        ∃ e : List (β × Rat),
          (∀ q ∈ e, 0 ≤ q.2) ∧
          sumRat (e.map Prod.snd) = sumRat (l.map Prod.snd) ∧
          ∀ f : β → Rat, rawExpect e f = sumRat (l.map fun p => p.2 * (g p.1).expect f) := by
      intro l
      induction l with
      | nil =>
        intro _
        exact ⟨[], by simp, by simp, fun _ => by simp [rawExpect]⟩
      | cons p ps ih =>
        intro hnn
        have hp : 0 ≤ p.2 := hnn p (by simp)
        rcases (g p.1).isFiniteDist with ⟨ep, hnnp, hsump, hexpp⟩
        rcases ih (fun q hq => hnn q (by simp [hq])) with ⟨eps, hnnps, hsumps, hexpps⟩
        refine ⟨(ep.map fun q => (q.1, p.2 * q.2)) ++ eps, ?_, ?_, ?_⟩
        · intro q hq
          rcases List.mem_append.mp hq with h1 | h2
          · rcases List.mem_map.mp h1 with ⟨r, hr, rfl⟩
            exact Rat.mul_nonneg hp (hnnp r hr)
          · exact hnnps q h2
        · simp only [List.map_append, sumRat_append, List.map_map, Function.comp_def, hsumps]
          have h1 : sumRat (ep.map fun x => p.2 * x.2) = p.2 * sumRat (ep.map Prod.snd) :=
            sumRat_map_mul_left p.2 ep Prod.snd
          rw [h1, hsump]
          simp
        · intro f
          change sumRat (((ep.map fun q => (q.1, p.2 * q.2)) ++ eps).map fun q => q.2 * f q.1) = _
          rw [List.map_append, sumRat_append]
          change sumRat ((ep.map fun q => (q.1, p.2 * q.2)).map fun q => q.2 * f q.1) + rawExpect eps f = _
          rw [hexpps f, List.map_cons, sumRat_cons, hexpp f]
          simp only [rawExpect, List.map_map, Function.comp_def]
          have h2 : sumRat (ep.map fun x => p.2 * x.2 * f x.1) =
              p.2 * sumRat (ep.map fun x => x.2 * f x.1) := by
            rw [← sumRat_map_mul_left]
            apply sumRat_congr
            intro x _
            grind
          rw [h2]
    rcases hbuild e₁ hnn₁ with ⟨e, hnn, hsum, hexp⟩
    refine ⟨e, hnn, by rw [hsum, hsum₁], fun f => ?_⟩
    rw [hexp₁, rawExpect, hexp f]

/-- Pushforward (functorial map) of a distribution along `f`. -/
def map {α : Type u} {β : Type v} (f : α → β) (d : Dist α) : Dist β :=
  d.bind (fun a => Dist.pure (f a))

instance : Monad Dist where
  pure := Dist.pure
  bind := Dist.bind
  map := Dist.map

@[simp] theorem expect_pure {α : Type u} (a : α) (f : α → Rat) :
    (Dist.pure a).expect f = f a := rfl

@[simp] theorem expect_bind {α : Type u} {β : Type v} (d : Dist α) (g : α → Dist β) (f : β → Rat) :
    (d.bind g).expect f = d.expect (fun a => (g a).expect f) := rfl

@[simp] theorem expect_map {α : Type u} {β : Type v} (h : α → β) (d : Dist α) (f : β → Rat) :
    (d.map h).expect f = d.expect (fun a => f (h a)) := rfl

@[simp] theorem pure_bind {α : Type u} {β : Type v} (a : α) (g : α → Dist β) :
    (Dist.pure a).bind g = g a := rfl

@[simp] theorem bind_pure {α : Type u} (d : Dist α) :
    d.bind Dist.pure = d := rfl

@[simp] theorem bind_assoc {α : Type u} {β : Type v} {γ : Type w}
    (d : Dist α) (g : α → Dist β) (h : β → Dist γ) :
    (d.bind g).bind h = d.bind (fun a => (g a).bind h) := rfl

@[simp] theorem map_pure {α : Type u} {β : Type v} (f : α → β) (a : α) :
    (Dist.pure a).map f = Dist.pure (f a) := rfl

@[simp] theorem map_map {α : Type u} {β : Type v} {γ : Type w}
    (g : β → γ) (f : α → β) (d : Dist α) :
    (d.map f).map g = d.map (fun a => g (f a)) := rfl

@[simp] theorem bind_map {α : Type u} {β : Type v} {γ : Type w}
    (d : Dist α) (f : α → β) (g : β → Dist γ) :
    (d.map f).bind g = d.bind (fun a => g (f a)) := rfl

@[simp] theorem map_bind {α : Type u} {β : Type v} {γ : Type w}
    (d : Dist α) (g : α → Dist β) (f : β → γ) :
    (d.bind g).map f = d.bind (fun a => (g a).map f) := rfl

@[simp] theorem map_id {α : Type u} (d : Dist α) : d.map id = d := rfl

instance : LawfulMonad Dist := LawfulMonad.mk'
  (id_map := fun _ => rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun _ _ _ => rfl)

/-- Linearity: expectation of a constant is that constant. -/
@[simp] theorem expect_const {α : Type u} (d : Dist α) (c : Rat) :
    d.expect (fun _ => c) = c := by
  rcases d.isFiniteDist with ⟨e, _, hsum, hexp⟩
  rw [hexp, rawExpect, sumRat_map_mul_right c e Prod.snd, hsum]
  grind

/-- Linearity: expectation preserves addition. -/
theorem expect_add {α : Type u} (d : Dist α) (f g : α → Rat) :
    d.expect (fun a => f a + g a) = d.expect f + d.expect g := by
  rcases d.isFiniteDist with ⟨e, _, _, hexp⟩
  rw [hexp, hexp, hexp, rawExpect, rawExpect, rawExpect, ← sumRat_map_add]
  apply sumRat_congr
  intro p _
  grind

/-- Linearity: expectation preserves subtraction. -/
theorem expect_sub {α : Type u} (d : Dist α) (f g : α → Rat) :
    d.expect (fun a => f a - g a) = d.expect f - d.expect g := by
  rcases d.isFiniteDist with ⟨e, _, _, hexp⟩
  rw [hexp, hexp, hexp, rawExpect, rawExpect, rawExpect, ← sumRat_map_sub]
  apply sumRat_congr
  intro p _
  grind

/-- Linearity: expectation pulls out scalar factors. -/
theorem expect_mul_left {α : Type u} (d : Dist α) (c : Rat) (f : α → Rat) :
    d.expect (fun a => c * f a) = c * d.expect f := by
  rcases d.isFiniteDist with ⟨e, _, _, hexp⟩
  rw [hexp, hexp, rawExpect, rawExpect, ← sumRat_map_mul_left]
  apply sumRat_congr
  intro p _
  grind

/-- Nonnegativity of expectation. -/
theorem expect_nonneg {α : Type u} (d : Dist α) (f : α → Rat) (h : ∀ a, 0 ≤ f a) :
    0 ≤ d.expect f := by
  rcases d.isFiniteDist with ⟨e, hnn, _, hexp⟩
  rw [hexp, rawExpect]
  apply sumRat_nonneg
  intro x hx
  rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
  exact Rat.mul_nonneg (hnn p hp) (h p.1)

/-- Monotonicity of expectation. -/
theorem expect_mono {α : Type u} (d : Dist α) (f g : α → Rat) (h : ∀ a, f a ≤ g a) :
    d.expect f ≤ d.expect g := by
  have hsub : 0 ≤ d.expect (fun a => g a - f a) :=
    expect_nonneg d _ (fun a => by have := h a; grind)
  rw [expect_sub] at hsub
  grind

/-- Triangle inequality for expectation: `|E[f]| ≤ E[|f|]`. -/
theorem abs_expect_le {α : Type u} (d : Dist α) (f : α → Rat) :
    (d.expect f).abs ≤ d.expect (fun a => (f a).abs) := by
  rw [rat_abs_le_iff]
  constructor
  · exact expect_mono d f (fun a => (f a).abs) (fun a => rat_le_abs (f a))
  · have hneg : d.expect (fun a => -f a) = (-1 : Rat) * d.expect f := by
      rw [← expect_mul_left]
      congr 1; funext a; grind
    have hle : d.expect (fun a => -f a) ≤ d.expect (fun a => (f a).abs) :=
      expect_mono d (fun a => -f a) (fun a => (f a).abs) (fun a => rat_neg_le_abs (f a))
    grind

/-- Commutativity of independent draws (Fubini's theorem for `Dist`). -/
theorem bind_comm {α : Type u} {β : Type v} {γ : Type w}
    (d₁ : Dist α) (d₂ : Dist β) (g : α → β → Dist γ) :
    d₁.bind (fun a => d₂.bind (fun b => g a b)) =
    d₂.bind (fun b => d₁.bind (fun a => g a b)) := by
  apply Dist.ext
  intro f
  rcases d₁.isFiniteDist with ⟨e₁, _, _, hexp₁⟩
  rcases d₂.isFiniteDist with ⟨e₂, _, _, hexp₂⟩
  simp only [expect_bind]
  rw [hexp₁, hexp₂, rawExpect, rawExpect]
  have hL : sumRat (e₁.map fun p => p.2 * d₂.expect (fun b => (g p.1 b).expect f)) =
      sumRat (e₁.map fun p => sumRat (e₂.map fun q => p.2 * q.2 * (g p.1 q.1).expect f)) := by
    apply sumRat_congr
    intro p _
    rw [hexp₂, rawExpect, ← sumRat_map_mul_left]
    apply sumRat_congr
    intro q _
    grind
  have hR : sumRat (e₂.map fun q => q.2 * d₁.expect (fun a => (g a q.1).expect f)) =
      sumRat (e₂.map fun q => sumRat (e₁.map fun p => p.2 * q.2 * (g p.1 q.1).expect f)) := by
    apply sumRat_congr
    intro q _
    rw [hexp₁, rawExpect, ← sumRat_map_mul_left]
    apply sumRat_congr
    intro p _
    grind
  rw [hL, hR]
  exact sumRat_swap e₁ e₂ (fun p q => p.2 * q.2 * (g p.1 q.1).expect f)

/-- Discarding the result of an independent distribution leaves the inner distribution unchanged. -/
theorem bind_const {α : Type u} {β : Type v} (d : Dist α) (d' : Dist β) :
    d.bind (fun _ => d') = d' := by
  apply Dist.ext
  intro f
  simp only [expect_bind, expect_const]

/-- Fubini's theorem directly on expectations: swapping two independent expectations. -/
theorem expect_bind_comm {α : Type u} {β : Type v} (d₁ : Dist α) (d₂ : Dist β)
    (f : α → β → Rat) :
    d₁.expect (fun a => d₂.expect (fun b => f a b)) =
    d₂.expect (fun b => d₁.expect (fun a => f a b)) := by
  have h := congrArg (fun d => d.expect (fun p : α × β => f p.1 p.2))
    (bind_comm d₁ d₂ (fun a b => Dist.pure (a, b)))
  simpa only [expect_bind, expect_pure] using h

/-- Linearity of expectation over finite sums (`sumRat`). -/
theorem expect_sumRat {α : Type u} {β : Type v} (d : Dist α) (xs : List β) (f : β → α → Rat) :
    d.expect (fun a => sumRat (xs.map fun b => f b a)) =
    sumRat (xs.map fun b => d.expect (f b)) := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, sumRat]
    rw [expect_add, ih]

/-- Support predicate without `DecidableEq α` or `Classical.choice`: `a` is in the
support of `d` iff every nonnegative observable with expectation `0` vanishes at `a`. -/
def inSupport {α : Type u} (a : α) (d : Dist α) : Prop :=
  ∀ f : α → Rat, (∀ x, 0 ≤ f x) → d.expect f = 0 → f a = 0

/-- Bind congruence restricted to elements in the support of `d`. -/
theorem bind_congr_support {α : Type u} {β : Type v}
    (d : Dist α) {g₁ g₂ : α → Dist β}
    (h : ∀ a, inSupport a d → g₁ a = g₂ a) :
    d.bind g₁ = d.bind g₂ := by
  apply Dist.ext
  intro f
  rcases d.isFiniteDist with ⟨e, hnn, _, hexp⟩
  simp only [expect_bind]
  rw [hexp, hexp, rawExpect, rawExpect]
  apply sumRat_congr
  intro p hp
  by_cases hw : p.2 = 0
  · simp [hw]
  · have hsup : inSupport p.1 d := by
      intro k hk hzero
      rw [hexp, rawExpect] at hzero
      have hterm := sumRat_eq_zero_of_nonneg e (fun q => q.2 * k q.1)
        (fun q hq => Rat.mul_nonneg (hnn q hq) (hk q.1)) hzero p hp
      exact rat_eq_zero_of_mul_eq_zero hterm hw
    rw [h p.1 hsup]

/-- Probability of `true` under a Boolean distribution. -/
def probBool (d : Dist Bool) : Rat :=
  d.expect (fun b => if b then 1 else 0)

/-- Probability of a computable Boolean event `p`. -/
def probEvent {α : Type u} (d : Dist α) (p : α → Bool) : Rat :=
  d.expect (fun a => if p a then 1 else 0)

@[simp] theorem probBool_pure (b : Bool) :
    probBool (Dist.pure b) = if b then 1 else 0 := rfl

@[simp] theorem probBool_bind {α : Type u} (d : Dist α) (g : α → Dist Bool) :
    probBool (d.bind g) = d.expect (fun a => probBool (g a)) := rfl

theorem probBool_nonneg (d : Dist Bool) : 0 ≤ probBool d :=
  expect_nonneg d _ (fun b => by cases b <;> grind)

theorem probBool_le_one (d : Dist Bool) : probBool d ≤ 1 := by
  have h := expect_mono d (fun b => if b then (1 : Rat) else 0) (fun _ => 1)
    (fun b => by cases b <;> grind)
  simpa [probBool] using h

theorem probEvent_nonneg {α : Type u} (d : Dist α) (p : α → Bool) : 0 ≤ probEvent d p :=
  expect_nonneg d _ (fun a => by cases p a <;> grind)

theorem probEvent_le_one {α : Type u} (d : Dist α) (p : α → Bool) : probEvent d p ≤ 1 := by
  have h := expect_mono d (fun a => if p a then (1 : Rat) else 0) (fun _ => 1)
    (fun a => by cases p a <;> grind)
  simpa [probEvent] using h

/-- Flipping the output bit complements the `true` probability. -/
theorem probBool_not (d : Dist Bool) :
    probBool (d.map Bool.not) = 1 - probBool d := by
  simp only [probBool, expect_map]
  have h : (fun b : Bool => if (!b) then (1 : Rat) else 0) =
      (fun b : Bool => (1 : Rat) - (if b then 1 else 0)) := by
    funext b; cases b <;> grind
  rw [h, expect_sub, expect_const]

/-- Uniform distribution over `Fin n` for `0 < n`. -/
def uniformFin (n : Nat) (hn : 0 < n) : Dist (Fin n) where
  expect f := sumRat ((List.finRange n).map f) / (n : Rat)
  isFiniteDist := by
    refine ⟨(List.finRange n).map (fun i => (i, (1 : Rat) / (n : Rat))), ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
      exact rat_div_nonneg (by grind) (rat_natCast_nonneg n)
    · simp only [List.map_map, Function.comp_def]
      rw [sumRat_map_const, List.length_finRange]
      exact rat_mul_one_div (rat_natCast_ne_zero hn)
    · intro f
      simp only [rawExpect, List.map_map, Function.comp_def]
      have h : sumRat ((List.finRange n).map fun x => (1 : Rat) / (n : Rat) * f x) =
          ((1 : Rat) / (n : Rat)) * sumRat ((List.finRange n).map f) :=
        sumRat_map_mul_left _ _ _
      rw [h]
      rw [Rat.div_def, Rat.div_def]
      grind

@[simp] theorem expect_uniformFin (n : Nat) (hn : 0 < n) (f : Fin n → Rat) :
    (uniformFin n hn).expect f = sumRat ((List.finRange n).map f) / (n : Rat) := rfl

/-- Fair coin flip over `Bool`. -/
def coin : Dist Bool :=
  (uniformFin 2 (by omega)).map (fun i => i.val == 1)

/-- Uniform distribution over `BitVec k` (computable for any `k : Nat`). -/
def uniformBitVec (k : Nat) : Dist (BitVec k) :=
  (uniformFin (2 ^ k) (Nat.two_pow_pos k)).map (fun i => BitVec.ofFin i)

/-- Helper: `sumRat` over a list is invariant under permutation. -/
theorem sumRat_perm {l₁ l₂ : List Rat} (h : l₁.Perm l₂) : sumRat l₁ = sumRat l₂ := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; grind
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Helper: `List.finRange n` mapped by a bijection `e : Fin n → Fin n` is a permutation of `List.finRange n`. -/
theorem finRange_map_perm_of_bijective {n : Nat} (e : Fin n → Fin n)
    (hinj : ∀ x y, e x = e y → x = y) (hsurj : ∀ y, ∃ x, e x = y) :
    ((List.finRange n).map e).Perm (List.finRange n) := by
  have hnd₁ : ((List.finRange n).map e).Nodup := list_nodup_map hinj (List.nodup_finRange n)
  have hnd₂ : (List.finRange n).Nodup := List.nodup_finRange n
  rw [List.perm_ext_iff_of_nodup hnd₁ hnd₂]
  intro y
  simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
  exact hsurj y

/-- Bijection invariance of `uniformFin`: pushing `uniformFin n` along any bijection
`e : Fin n → Fin n` yields `uniformFin n` again. -/
theorem uniformFin_map_bijective {n : Nat} (hn : 0 < n) (e : Fin n → Fin n)
    (hinj : ∀ x y, e x = e y → x = y) (hsurj : ∀ y, ∃ x, e x = y) :
    (uniformFin n hn).map e = uniformFin n hn := by
  apply Dist.ext
  intro f
  simp only [expect_map, expect_uniformFin]
  have hperm : (((List.finRange n).map e).map f).Perm ((List.finRange n).map f) :=
    (finRange_map_perm_of_bijective e hinj hsurj).map f
  have hsum := sumRat_perm hperm
  simp only [List.map_map, Function.comp_def] at hsum
  rw [hsum]

/-- Product-uniform factorization: drawing independently from `Fin a` and `Fin b`
is identical to drawing from `Fin (a * b)` and splitting via div/mod. -/
theorem uniformFin_mul_split {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (uniformFin (a * b) (Nat.mul_pos ha hb)).map
      (fun k => ((⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩ : Fin a),
                 (⟨k.val % b, Nat.mod_lt k.val hb⟩ : Fin b))) =
    (uniformFin a ha).bind (fun i => (uniformFin b hb).map (fun j => (i, j))) := by
  apply Dist.ext
  intro f
  simp only [expect_map, expect_bind, expect_uniformFin]
  have hrhs : sumRat ((List.finRange a).map fun i => sumRat ((List.finRange b).map fun j => f (i, j)) / (b : Rat)) / (a : Rat) =
      sumRat ((List.finRange a).map fun i => sumRat ((List.finRange b).map fun j => f (i, j))) / ((a * b : Nat) : Rat) := by
    have h1 : sumRat ((List.finRange a).map fun i => sumRat ((List.finRange b).map fun j => f (i, j)) / (b : Rat)) =
        sumRat ((List.finRange a).map fun i => sumRat ((List.finRange b).map fun j => f (i, j))) / (b : Rat) := by
      simp only [Rat.div_def]
      exact sumRat_map_mul_right (b : Rat)⁻¹ (List.finRange a) _
    rw [h1, rat_div_div]
    congr 1
    grind
  rw [hrhs]
  congr 1
  let pairOf : Fin (a * b) → Fin a × Fin b := fun k =>
    (⟨k.val / b, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm a b))⟩,
     ⟨k.val % b, Nat.mod_lt k.val hb⟩)
  let lhsList := (List.finRange (a * b)).map pairOf
  let rhsList := (List.finRange a).flatMap (fun i => (List.finRange b).map (fun j => (i, j)))
  have hndL : lhsList.Nodup := by
    apply list_nodup_map _ (List.nodup_finRange (a * b))
    intro x y hxy
    simp only [pairOf, Prod.mk.injEq, Fin.mk.injEq] at hxy
    apply Fin.ext
    have hx := Nat.div_add_mod x.val b
    have hy := Nat.div_add_mod y.val b
    rw [hxy.1, hxy.2] at hx
    omega
  have hndR : rhsList.Nodup := by
    apply list_nodup_flatMap (List.nodup_finRange a)
    · intro i _
      exact list_nodup_map (fun j₁ j₂ h => by injection h) (List.nodup_finRange b)
    · intro i₁ _ i₂ _ hne p hp₁ hp₂
      rcases List.mem_map.mp hp₁ with ⟨j₁, _, rfl⟩
      rcases List.mem_map.mp hp₂ with ⟨j₂, _, hEq⟩
      injection hEq with hi _
      exact hne hi.symm
  have hperm : lhsList.Perm rhsList := by
    rw [List.perm_ext_iff_of_nodup hndL hndR]
    intro ⟨i, j⟩
    simp only [lhsList, rhsList, List.mem_map, List.mem_finRange, true_and, List.mem_flatMap]
    constructor
    · intro _
      exact ⟨i, j, rfl⟩
    · intro _
      have hlt : i.val * b + j.val < a * b := by
        have hi : i.val + 1 ≤ a := i.isLt
        have hj : j.val < b := j.isLt
        have hmul : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b hi
        rw [Nat.add_mul, Nat.one_mul] at hmul
        omega
      refine ⟨⟨i.val * b + j.val, hlt⟩, ?_⟩
      simp only [pairOf, Prod.mk.injEq]
      constructor
      · apply Fin.ext
        dsimp
        have h1 : (i.val * b + j.val) / b = i.val + j.val / b := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb, Nat.add_comm]
        rw [h1, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      · apply Fin.ext
        dsimp
        rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.isLt]
  have hsum := sumRat_perm (hperm.map f)
  simp only [lhsList, rhsList, List.map_map, Function.comp_def] at hsum
  rw [hsum, sumRat_flatMap]
  simp only [List.map_map, Function.comp_def]

/-- Uniform draw over `Fin (a + b)` splits as a weighted convex combination of
uniform draws over `Fin a` and `Fin b`. -/
theorem expect_uniformFin_add {a b : Nat} (ha : 0 < a) (hb : 0 < b) (f : Fin (a + b) → Rat) :
    ((a + b : Nat) : Rat) * (uniformFin (a + b) (by omega)).expect f =
    (a : Rat) * (uniformFin a ha).expect (fun i => f ⟨i.val, by omega⟩) +
    (b : Rat) * (uniformFin b hb).expect (fun j => f ⟨a + j.val, by omega⟩) := by
  simp only [expect_uniformFin]
  rw [rat_mul_div_cancel (rat_natCast_ne_zero (by omega)),
      rat_mul_div_cancel (rat_natCast_ne_zero ha),
      rat_mul_div_cancel (rat_natCast_ne_zero hb)]
  let lhsList := List.finRange (a + b)
  let rhsList := (List.finRange a).map (fun i => (⟨i.val, by omega⟩ : Fin (a + b))) ++
                 (List.finRange b).map (fun j => (⟨a + j.val, by omega⟩ : Fin (a + b)))
  have hndL : lhsList.Nodup := List.nodup_finRange (a + b)
  have hndR : rhsList.Nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact list_nodup_map (fun i₁ i₂ h => Fin.ext (by injection h)) (List.nodup_finRange a)
    · exact list_nodup_map
        (fun j₁ j₂ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (List.nodup_finRange b)
    · intro x hx y hy hEq
      subst hEq
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨j, _, hEq'⟩
      have := congrArg Fin.val hEq'
      dsimp at this
      omega
  have hperm : lhsList.Perm rhsList := by
    rw [List.perm_ext_iff_of_nodup hndL hndR]
    intro k
    simp only [lhsList, rhsList, List.mem_finRange, List.mem_append, List.mem_map, true_and, true_iff]
    by_cases hk : k.val < a
    · left; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · right; exact ⟨⟨k.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hsum := sumRat_perm (hperm.map f)
  simp only [lhsList, rhsList, List.map_append, List.map_map, Function.comp_def, sumRat_append] at hsum
  exact hsum

/-- Uniform draw over `BitVec (m + n)` splits as independent draws of `BitVec m` and `BitVec n`. -/
theorem uniformBitVec_append (m n : Nat) :
    (uniformBitVec m).bind (fun x => (uniformBitVec n).map (fun y => BitVec.append x y)) =
    uniformBitVec (m + n) := by
  simp only [uniformBitVec]
  have hsplit := uniformFin_mul_split (Nat.two_pow_pos m) (Nat.two_pow_pos n)
  apply Dist.ext
  intro f
  have hmul : ((uniformFin (2 ^ m) (Nat.two_pow_pos m)).bind fun i =>
      (uniformFin (2 ^ n) (Nat.two_pow_pos n)).map fun j => (i, j)).expect
      (fun p => f (BitVec.append (BitVec.ofFin p.1) (BitVec.ofFin p.2))) =
    ((uniformFin (2 ^ m * 2 ^ n) (Nat.mul_pos (Nat.two_pow_pos m) (Nat.two_pow_pos n))).map
      (fun k => ((⟨k.val / 2 ^ n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq k.isLt (Nat.mul_comm (2 ^ m) (2 ^ n)))⟩ : Fin (2 ^ m)),
                 (⟨k.val % 2 ^ n, Nat.mod_lt k.val (Nat.two_pow_pos n)⟩ : Fin (2 ^ n))))).expect
      (fun p => f (BitVec.append (BitVec.ofFin p.1) (BitVec.ofFin p.2))) := by
    rw [hsplit]
  simp only [expect_bind, expect_map] at hmul ⊢
  rw [hmul]
  simp only [expect_uniformFin]
  have hpow : 2 ^ (m + n) = 2 ^ m * 2 ^ n := Nat.pow_add 2 m n
  have hEqNum : sumRat ((List.finRange (2 ^ m * 2 ^ n)).map fun a =>
      f (BitVec.append
        (BitVec.ofFin ⟨a.val / 2 ^ n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm (2 ^ m) (2 ^ n)))⟩)
        (BitVec.ofFin ⟨a.val % 2 ^ n, Nat.mod_lt a.val (Nat.two_pow_pos n)⟩))) =
      sumRat ((List.finRange (2 ^ (m + n))).map fun a => f (BitVec.ofFin a)) := by
    have hstep : ∀ (a : Fin (2 ^ m * 2 ^ n)),
        BitVec.append
          (BitVec.ofFin ⟨a.val / 2 ^ n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm (2 ^ m) (2 ^ n)))⟩)
          (BitVec.ofFin ⟨a.val % 2 ^ n, Nat.mod_lt a.val (Nat.two_pow_pos n)⟩) =
        BitVec.ofFin (a.cast hpow.symm) := by
      intro a
      apply BitVec.eq_of_toNat_eq
      change (BitVec.ofFin _ ++ BitVec.ofFin _).toNat = (BitVec.ofFin (a.cast hpow.symm)).toNat
      rw [BitVec.toNat_append, BitVec.toNat_ofFin, BitVec.toNat_ofFin, BitVec.toNat_ofFin, Fin.val_cast]
      rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt a.val (Nat.two_pow_pos n)), Nat.shiftLeft_eq]
      have hmod := Nat.div_add_mod a.val (2 ^ n)
      rw [Nat.mul_comm] at hmod
      exact hmod
    have hrew : sumRat ((List.finRange (2 ^ m * 2 ^ n)).map fun a =>
        f (BitVec.append
          (BitVec.ofFin ⟨a.val / 2 ^ n, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq a.isLt (Nat.mul_comm (2 ^ m) (2 ^ n)))⟩)
          (BitVec.ofFin ⟨a.val % 2 ^ n, Nat.mod_lt a.val (Nat.two_pow_pos n)⟩))) =
        sumRat ((List.finRange (2 ^ m * 2 ^ n)).map fun a => f (BitVec.ofFin (a.cast hpow.symm))) :=
      sumRat_congr _ _ _ (fun a _ => by rw [hstep a])
    rw [hrew]
    have hperm : ((List.finRange (2 ^ m * 2 ^ n)).map (Fin.cast hpow.symm)).Perm (List.finRange (2 ^ (m + n))) := by
      have hnd₁ : ((List.finRange (2 ^ m * 2 ^ n)).map (Fin.cast hpow.symm)).Nodup :=
        list_nodup_map (fun x y h => Fin.ext (by have := congrArg Fin.val h; simpa using this))
          (List.nodup_finRange _)
      rw [List.perm_ext_iff_of_nodup hnd₁ (List.nodup_finRange _)]
      intro y
      simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
      exact ⟨y.cast hpow, by apply Fin.ext; simp⟩
    have hsum := sumRat_perm (hperm.map (fun a => f (BitVec.ofFin a)))
    simp only [List.map_map, Function.comp_def] at hsum
    exact hsum
  rw [hEqNum]
  congr 1
  exact congrArg (fun k : Nat => (k : Rat)) hpow.symm

end Dist

end ConstructiveReductions
