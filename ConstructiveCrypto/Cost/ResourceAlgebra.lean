import ConstructiveCrypto.Comp.RedFamily

/-!
# Pluggable Cost Models (`ResourceAlgebra`, `CostModel`, `ATCost`, `RAMCost`)

Implements the **Bernstein–Lange Appendix B.6** modular cost layer:
an abstract `ResourceAlgebra R` supporting sequential composition (`seq`), worst-case
branching (`join`), and monotonicity (`le`), instantiated to:
- **Query / Op Count (`Nat`)**
- **RAM (`Time × Space`)**
- **Bernstein–Lange AT (`Area × Time`, scalar metric `area * time`)**

Together with an inductive `AdvCostLe` / `RedCostLe` cost judgment and the generic
reduction cost-composition theorem.
-/

namespace ConstructiveCrypto

/-- Abstract ordered resource algebra for cost metrics (covers additive query/NAND counts,
RAM `(Time, Space)`, and Bernstein–Lange `AT (Area, Time)`). -/
class ResourceAlgebra (R : Type) where
  /-- Resource partial/preorder relation `x ≤ y`. -/
  le : R → R → Prop
  /-- Zero resource cost (unit for `seq`). -/
  zero : R
  /-- Sequential composition of resource costs. -/
  seq : R → R → R
  /-- Worst-case branching join (upper bound across execution branches). -/
  join : R → R → R
  /-- Reflexivity of `le`. -/
  le_refl : ∀ x, le x x
  /-- Transitivity of `le`. -/
  le_trans : ∀ {x y z}, le x y → le y z → le x z
  /-- Left identity of `zero` for `seq`. -/
  seq_zero_left : ∀ x, seq zero x = x
  /-- Right identity of `zero` for `seq`. -/
  seq_zero_right : ∀ x, seq x zero = x
  /-- Associativity of `seq`. -/
  seq_assoc : ∀ x y z, seq (seq x y) z = seq x (seq y z)
  /-- Monotonicity of `seq` in both arguments. -/
  seq_mono : ∀ {a b c d}, le a b → le c d → le (seq a c) (seq b d)
  /-- Left upper-bound property of `join`. -/
  le_join_left : ∀ x y, le x (join x y)
  /-- Right upper-bound property of `join`. -/
  le_join_right : ∀ x y, le y (join x y)
  /-- Least-upper-bound property of `join`. -/
  join_lub : ∀ {x y z}, le x z → le y z → le (join x y) z

namespace ResourceAlgebra

/-- Iterated sequential composition `repeatN n c = c ⬝ c ⬝ ... ⬝ c` (`n` times). -/
def repeatN {R : Type} [ra : ResourceAlgebra R] : Nat → R → R
  | 0, _     => ra.zero
  | n + 1, c => ra.seq c (repeatN n c)

theorem repeatN_add {R : Type} [ra : ResourceAlgebra R] (m n : Nat) (c : R) :
    repeatN (m + n) c = ra.seq (repeatN m c) (repeatN n c) := by
  induction m with
  | zero => simp [repeatN, ra.seq_zero_left]
  | succ k ih =>
    have h : (k + 1) + n = (k + n) + 1 := by omega
    rw [h]
    simp only [repeatN, ih, ra.seq_assoc]

/-- Additive scalar cost algebra (`Nat`: query count, NAND gates, randomness bits, op count). -/
instance instNat : ResourceAlgebra Nat where
  le := Nat.le
  zero := 0
  seq := Nat.add
  join := Nat.max
  le_refl := Nat.le_refl
  le_trans := Nat.le_trans
  seq_zero_left := Nat.zero_add
  seq_zero_right := Nat.add_zero
  seq_assoc := Nat.add_assoc
  seq_mono h₁ h₂ := Nat.add_le_add h₁ h₂
  le_join_left := Nat.le_max_left
  le_join_right := Nat.le_max_right
  join_lub h₁ h₂ := Nat.max_le.mpr ⟨h₁, h₂⟩

end ResourceAlgebra

/-- RAM cost metric: sequential time adds, space takes maximum. -/
structure RAMCost where
  /-- Sequential step count (adds across sequential composition). -/
  time  : Nat
  /-- Peak memory usage (takes maximum across sequential composition). -/
  space : Nat
  deriving DecidableEq, Repr

instance : ResourceAlgebra RAMCost where
  le a b := a.time ≤ b.time ∧ a.space ≤ b.space
  zero := ⟨0, 0⟩
  seq a b := ⟨a.time + b.time, Nat.max a.space b.space⟩
  join a b := ⟨Nat.max a.time b.time, Nat.max a.space b.space⟩
  le_refl x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans h₁ h₂ := ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩
  seq_zero_left x := by cases x; simp
  seq_zero_right x := by cases x; simp
  seq_assoc x y z := by
    cases x; cases y; cases z
    simp [Nat.add_assoc, Nat.max_assoc]
  seq_mono h₁ h₂ := ⟨Nat.add_le_add h₁.1 h₂.1, Nat.max_le.mpr ⟨Nat.le_trans h₁.2 (Nat.le_max_left _ _), Nat.le_trans h₂.2 (Nat.le_max_right _ _)⟩⟩
  le_join_left _ _ := ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_join_right _ _ := ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  join_lub h₁ h₂ := ⟨Nat.max_le.mpr ⟨h₁.1, h₂.1⟩, Nat.max_le.mpr ⟨h₁.2, h₂.2⟩⟩

/-- **Bernstein–Lange AT cost metric** (Appendix B.3):
tracks circuit `area` and wall-clock `time` with scalar price-performance cost `area * time`.
Under sequential composition without hardware reuse, area adds conservatively and time adds. -/
structure ATCost where
  /-- Circuit area (silicon footprint). -/
  area : Nat
  /-- Wall-clock execution time. -/
  time : Nat
  deriving DecidableEq, Repr

/-- Scalar Bernstein–Lange `AT` product `area * time`. -/
def ATCost.product (c : ATCost) : Nat := c.area * c.time

instance : ResourceAlgebra ATCost where
  le a b := a.area ≤ b.area ∧ a.time ≤ b.time
  zero := ⟨0, 0⟩
  seq a b := ⟨a.area + b.area, a.time + b.time⟩
  join a b := ⟨Nat.max a.area b.area, Nat.max a.time b.time⟩
  le_refl x := ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans h₁ h₂ := ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩
  seq_zero_left x := by cases x; simp
  seq_zero_right x := by cases x; simp
  seq_assoc x y z := by cases x; cases y; cases z; simp [Nat.add_assoc]
  seq_mono h₁ h₂ := ⟨Nat.add_le_add h₁.1 h₂.1, Nat.add_le_add h₁.2 h₂.2⟩
  le_join_left _ _ := ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_join_right _ _ := ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  join_lub h₁ h₂ := ⟨Nat.max_le.mpr ⟨h₁.1, h₂.1⟩, Nat.max_le.mpr ⟨h₁.2, h₂.2⟩⟩

/-- Monotonicity of the scalar `AT` product `area * time` with respect to `ResourceAlgebra.le`. -/
theorem ATCost.product_mono {a b : ATCost} (h : ResourceAlgebra.le a b) :
    a.product ≤ b.product :=
  Nat.mul_le_mul h.1 h.2

/-- A concrete cost assignment for oracle calls, discrete randomness, typed primitive ops,
and local reduction state accesses in a `ResourceAlgebra R`. -/
structure CostModel (OpI O_I R : Type) [ResourceAlgebra R] where
  /-- Cost of issuing oracle query `q : O_I`. -/
  oracleCost : O_I → R
  /-- Cost of executing primitive randomness draw `r : RandOp`. -/
  randCost   : RandOp → R
  /-- Cost of invoking typed primitive operation `p : OpI`. -/
  opCost     : OpI → R
  /-- Cost of reading local reduction state (`RedI.getState`). -/
  readCost   : R
  /-- Cost of writing local reduction state (`RedI.setState`). -/
  writeCost  : R

/-- Standard query-counting `CostModel` in `Nat`. -/
def CostModel.queryCount (OpI O_I : Type) : CostModel OpI O_I Nat where
  oracleCost _ := 1
  randCost _   := 0
  opCost _     := 0
  readCost     := 0
  writeCost    := 0

/-- Standard randomness-counting `CostModel` in `Nat` (counts `uniformFin` draws). -/
def CostModel.randCount (OpI O_I : Type) : CostModel OpI O_I Nat where
  oracleCost _ := 0
  randCost _   := 1
  opCost _     := 0
  readCost     := 0
  writeCost    := 0

/-- Standard primitive-op counting `CostModel` in `Nat` (counts typed `.op` calls). -/
def CostModel.opCount (OpI O_I : Type) : CostModel OpI O_I Nat where
  oracleCost _ := 0
  randCost _   := 0
  opCost _     := 1
  readCost     := 0
  writeCost    := 0

/-- Cost of a single `AdvI` call under `M`. -/
def CostModel.advStepCost {OpI O_I R : Type} [ResourceAlgebra R]
    (M : CostModel OpI O_I R) : AdvI OpI O_I → R
  | .oracle q => M.oracleCost q
  | .rand r   => M.randCost r
  | .op p     => M.opCost p

/-- Cost of a single `RedI` call under `M`. -/
def CostModel.redStepCost {OpI O_I S R : Type} [ResourceAlgebra R]
    (M : CostModel OpI O_I R) : RedI OpI O_I S → R
  | .oracle q   => M.oracleCost q
  | .rand r     => M.randCost r
  | .op p       => M.opCost p
  | .getState   => M.readCost
  | .setState _ => M.writeCost

/-- Inductive worst-case cost bound for an `AdvComp` under `CostModel M`. -/
inductive AdvCostLe {OpI O_I R : Type} [ra : ResourceAlgebra R]
    (M : CostModel OpI O_I R) {Op : OracleSpec OpI} {O : OracleSpec O_I} :
    {α : Type} → R → AdvComp Op O α → Prop where
  /-- A pure return has cost `zero`. -/
  | pure {α : Type} (a : α) : AdvCostLe M ra.zero (.pure a)
  /-- A step `i` followed by continuation `k` (bounded by `c` on every branch) costs `seq (advStepCost i) c`. -/
  | call {α : Type} {c : R} (i : AdvI OpI O_I) (k : AdvSpec Op O i → AdvComp Op O α) :
      (∀ r, AdvCostLe M c (k r)) → AdvCostLe M (ra.seq (M.advStepCost i) c) (.call i k)
  /-- Weakening: any bound `c₁` can be relaxed to `c₂ ≥ c₁`. -/
  | mono {α : Type} {c₁ c₂ : R} {comp : AdvComp Op O α} :
      AdvCostLe M c₁ comp → ra.le c₁ c₂ → AdvCostLe M c₂ comp

/-- Inductive worst-case cost bound for a `RedComp` under `CostModel M`. -/
inductive RedCostLe {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    (M : CostModel OpI O_I R) {Op : OracleSpec OpI} {O : OracleSpec O_I} :
    {α : Type} → R → RedComp Op O S α → Prop where
  /-- A pure return has cost `zero`. -/
  | pure {α : Type} (a : α) : RedCostLe M ra.zero (.pure a)
  /-- A reduction step `i` followed by continuation `k` (bounded by `c`) costs `seq (redStepCost i) c`. -/
  | call {α : Type} {c : R} (i : RedI OpI O_I S) (k : RedSpec Op O S i → RedComp Op O S α) :
      (∀ r, RedCostLe M c (k r)) → RedCostLe M (ra.seq (M.redStepCost i) c) (.call i k)
  /-- Weakening: any bound `c₁` can be relaxed to `c₂ ≥ c₁`. -/
  | mono {α : Type} {c₁ c₂ : R} {comp : RedComp Op O S α} :
      RedCostLe M c₁ comp → ra.le c₁ c₂ → RedCostLe M c₂ comp

/-- Cost bounds compose sequentially across `Comp.bind`. -/
theorem AdvCostLe.bind {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    {c₁ c₂ : R} {a : AdvComp Op O α} {f : α → AdvComp Op O β}
    (h₁ : AdvCostLe M c₁ a) (h₂ : ∀ x, AdvCostLe M c₂ (f x)) :
    AdvCostLe M (ra.seq c₁ c₂) (a.bind f) := by
  induction h₁ with
  | pure x =>
    rw [ra.seq_zero_left]
    exact h₂ x
  | call i k _ ih =>
    rw [ra.seq_assoc]
    exact .call i (fun r => (k r).bind f) ih
  | mono _ hle ih =>
    exact .mono ih (ra.seq_mono hle (ra.le_refl c₂))

theorem AdvCostLe.map {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    {c : R} {a : AdvComp Op O α} (f : α → β) (h : AdvCostLe M c a) :
    AdvCostLe M c (a.map f) := by
  unfold Comp.map
  have h' := AdvCostLe.bind h (fun x => AdvCostLe.pure (M := M) (f x))
  rw [ra.seq_zero_right] at h'
  exact h'

theorem RedCostLe.bind {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    {c₁ c₂ : R} {a : RedComp Op O S α} {f : α → RedComp Op O S β}
    (h₁ : RedCostLe M c₁ a) (h₂ : ∀ x, RedCostLe M c₂ (f x)) :
    RedCostLe M (ra.seq c₁ c₂) (a.bind f) := by
  induction h₁ with
  | pure x =>
    rw [ra.seq_zero_left]
    exact h₂ x
  | call i k _ ih =>
    rw [ra.seq_assoc]
    exact .call i (fun r => (k r).bind f) ih
  | mono _ hle ih =>
    exact .mono ih (ra.seq_mono hle (ra.le_refl c₂))

/-- Lowering local state does not increase cost (when `readCost = writeCost = zero`, or in general
paying at most the `RedCostLe` budget where state ops are free in `AdvCostLe`). -/
theorem advCostLe_lowerState {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α : Type}
    (hZeroLe : ∀ x : R, ra.le ra.zero x)
    {c : R} {comp : RedComp Op O S α} (s : S) (h : RedCostLe M c comp) :
    AdvCostLe M c (OracleReduction.lowerState comp s) := by
  induction h generalizing s with
  | pure a => exact .pure (a, s)
  | @call c' i k _ ih =>
    cases i with
    | oracle q => exact .call (.oracle q) _ (fun r => ih r s)
    | rand rd  => exact .call (.rand rd) _ (fun x => ih x s)
    | op p     => exact .call (.op p) _ (fun y => ih y s)
    | getState =>
      refine .mono (ih s s) ?_
      have h1 := ra.seq_mono (hZeroLe M.readCost) (ra.le_refl c')
      rw [ra.seq_zero_left] at h1
      exact h1
    | setState s' =>
      refine .mono (ih () s') ?_
      have h1 := ra.seq_mono (hZeroLe M.writeCost) (ra.le_refl c')
      rw [ra.seq_zero_left] at h1
      exact h1
  | mono _ hle ih => exact .mono (ih s) hle

/-- **Generic Reduction Cost Composition Theorem (Bernstein–Lange B.6 Cost Half)**:
Given an `OracleReduction r` whose initialization costs at most `c_init` and whose per-query
handler costs at most `c_step` under `M₁`, and an adversary `A` whose cost under `M₂` (where
outer oracle queries are charged `c_step`, while `.rand`/`.op` keep their `M₁` cost) is at most
`c_A`, the composed attack `r.applyToAdv A` costs at most `seq c_init c_A` under `M₁`! -/
theorem oracleReduction_costBound {OpI I₁ I₂ R : Type} [ra : ResourceAlgebra R]
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (M₁ : CostModel OpI I₁ R) (hZeroLe : ∀ x : R, ra.le ra.zero x)
    (r : OracleReduction Op O₁ O₂) (c_init c_step : R)
    (hinit : AdvCostLe M₁ c_init r.initialState)
    (hstep : ∀ q₂, RedCostLe M₁ c_step (r.queries q₂))
    {Out : Type} (A : AdvComp Op O₂ Out) (c_A : R)
    (hA : AdvCostLe
      { oracleCost := fun _ => c_step
        randCost := M₁.randCost
        opCost := M₁.opCost
        readCost := M₁.readCost
        writeCost := M₁.writeCost } c_A A) :
    AdvCostLe M₁ (ra.seq c_init c_A) (r.applyToAdv A) := by
  unfold OracleReduction.applyToAdv OracleReduction.applyToAdvWithState
  apply AdvCostLe.map
  have hlift : ∀ {α : Type} {c : R} (comp : AdvComp Op O₂ α),
      AdvCostLe
        { oracleCost := fun _ => c_step
          randCost := M₁.randCost
          opCost := M₁.opCost
          readCost := M₁.readCost
          writeCost := M₁.writeCost } c comp →
      RedCostLe M₁ c (r.liftAdv comp) := by
    intro α c comp hcomp
    induction hcomp with
    | pure a => exact .pure a
    | call i k _ ih =>
      cases i with
      | oracle q₂ => exact RedCostLe.bind (hstep q₂) ih
      | rand rd   => exact RedCostLe.call (.rand rd) _ ih
      | op p      => exact RedCostLe.call (.op p) _ ih
    | mono _ hle ih => exact .mono ih hle
  exact AdvCostLe.bind hinit (fun sr => advCostLe_lowerState hZeroLe sr (hlift A hA))

/-- **Cost Composition for Combined Reduction Families (`RedFamily.combine`)**:
If every branch `idx` of a compiled reduction family `rf` satisfies the uniform cost budget
`(c_init, c_step)` under `M₁`, then the single compiled attack `(rf.combine hw).applyToAdv A`
costs at most one uniform index draw (`M₁.randCost (.uniformFin rf.weight)`) plus `seq c_init c_A`! -/
theorem redFamily_combine_costBound {OpI I₁ I₂ R : Type} [ra : ResourceAlgebra R]
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (M₁ : CostModel OpI I₁ R) (hZeroLe : ∀ x : R, ra.le ra.zero x)
    (rf : RedFamily Op O₁ O₂) (hw : 0 < rf.weight) (c_init c_step : R)
    (hinit : ∀ idx : Fin rf.weight, AdvCostLe M₁ c_init (rf.select idx).red.initialState)
    (hstep : ∀ (idx : Fin rf.weight) q₂, RedCostLe M₁ c_step ((rf.select idx).red.queries q₂))
    (D : AdvComp Op O₂ Bool) (c_D : R)
    (hD : AdvCostLe
      { oracleCost := fun _ => c_step
        randCost := M₁.randCost
        opCost := M₁.opCost
        readCost := M₁.readCost
        writeCost := M₁.writeCost } c_D D) :
    AdvCostLe M₁ (ra.seq (M₁.randCost (.uniformFin rf.weight hw)) (ra.seq c_init c_D))
      ((rf.combine hw).applyToAdv D) := by
  rw [RedFamily.combine_applyToAdv_eq]
  refine AdvCostLe.call (.rand (.uniformFin rf.weight hw)) _ (fun idx => ?_)
  have hbranch := oracleReduction_costBound M₁ hZeroLe (rf.select idx).red c_init c_step
    (hinit idx) (hstep idx) D c_D hD
  unfold OrientedReduction.applyToAdv
  split
  · exact AdvCostLe.map Bool.not hbranch
  · exact AdvCostLe.map id hbranch

end ConstructiveCrypto
