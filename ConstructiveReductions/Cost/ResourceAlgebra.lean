import ConstructiveReductions.Comp.ReductionFamily

/-!
# Pluggable Cost Models (`ResourceAlgebra`, `CostModel`, `ATCost`, `RAMCost`)

Implements the **Bernstein–Lange Appendix B.6** modular cost layer:
an abstract `ResourceAlgebra R` supporting sequential composition (`seq`), worst-case
branching (`join`), and monotonicity (`le`), instantiated to:
- **Query / Op Count (`Nat`)**
- **RAM (`Time × Space`)**
- **Bernstein–Lange AT (`Area × Time`, scalar metric `area * time`)**

Together with an inductive `AdversaryCostLe` / `ReductionCostLe` cost judgment and the generic
reduction cost-composition theorem.
-/

namespace ConstructiveReductions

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
  /-- Cost of reading local reduction state (`ReductionEffect.getState`). -/
  readCost   : R
  /-- Cost of writing local reduction state (`ReductionEffect.setState`). -/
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

/-- Cost of a single `AdversaryEffect` call under `M`. -/
def CostModel.adversaryStepCost {OpI O_I R : Type} [ResourceAlgebra R]
    (M : CostModel OpI O_I R) : AdversaryEffect OpI O_I → R
  | .oracle q => M.oracleCost q
  | .rand r   => M.randCost r
  | .op p     => M.opCost p

/-- Cost of a single `ReductionEffect` call under `M`. -/
def CostModel.reductionStepCost {OpI O_I S R : Type} [ResourceAlgebra R]
    (M : CostModel OpI O_I R) : ReductionEffect OpI O_I S → R
  | .oracle q   => M.oracleCost q
  | .rand r     => M.randCost r
  | .op p       => M.opCost p
  | .getState   => M.readCost
  | .setState _ => M.writeCost

/-- Inductive worst-case cost bound for an `AdversaryComp` under `CostModel M`. -/
inductive AdversaryCostLe {OpI O_I R : Type} [ra : ResourceAlgebra R]
    (M : CostModel OpI O_I R) {Op : OracleSpec OpI} {O : OracleSpec O_I} :
    {α : Type} → R → AdversaryComp Op O α → Prop where
  /-- A pure return has cost `zero`. -/
  | pure {α : Type} (a : α) : AdversaryCostLe M ra.zero (.pure a)
  /-- A step `i` followed by continuation `k` (bounded by `c` on every branch) costs `seq (adversaryStepCost i) c`. -/
  | call {α : Type} {c : R} (i : AdversaryEffect OpI O_I) (k : AdversarySpec Op O i → AdversaryComp Op O α) :
      (∀ r, AdversaryCostLe M c (k r)) → AdversaryCostLe M (ra.seq (M.adversaryStepCost i) c) (.call i k)
  /-- Weakening: any bound `c₁` can be relaxed to `c₂ ≥ c₁`. -/
  | mono {α : Type} {c₁ c₂ : R} {comp : AdversaryComp Op O α} :
      AdversaryCostLe M c₁ comp → ra.le c₁ c₂ → AdversaryCostLe M c₂ comp

/-- Inductive worst-case cost bound for a `ReductionComp` under `CostModel M`. -/
inductive ReductionCostLe {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    (M : CostModel OpI O_I R) {Op : OracleSpec OpI} {O : OracleSpec O_I} :
    {α : Type} → R → ReductionComp Op O S α → Prop where
  /-- A pure return has cost `zero`. -/
  | pure {α : Type} (a : α) : ReductionCostLe M ra.zero (.pure a)
  /-- A reduction step `i` followed by continuation `k` (bounded by `c`) costs `seq (reductionStepCost i) c`. -/
  | call {α : Type} {c : R} (i : ReductionEffect OpI O_I S) (k : ReductionSpec Op O S i → ReductionComp Op O S α) :
      (∀ r, ReductionCostLe M c (k r)) → ReductionCostLe M (ra.seq (M.reductionStepCost i) c) (.call i k)
  /-- Weakening: any bound `c₁` can be relaxed to `c₂ ≥ c₁`. -/
  | mono {α : Type} {c₁ c₂ : R} {comp : ReductionComp Op O S α} :
      ReductionCostLe M c₁ comp → ra.le c₁ c₂ → ReductionCostLe M c₂ comp

/-- Cost bounds compose sequentially across `Comp.bind`. -/
theorem AdversaryCostLe.bind {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    {c₁ c₂ : R} {a : AdversaryComp Op O α} {f : α → AdversaryComp Op O β}
    (h₁ : AdversaryCostLe M c₁ a) (h₂ : ∀ x, AdversaryCostLe M c₂ (f x)) :
    AdversaryCostLe M (ra.seq c₁ c₂) (a.bind f) := by
  induction h₁ with
  | pure x =>
    rw [ra.seq_zero_left]
    exact h₂ x
  | call i k _ ih =>
    rw [ra.seq_assoc]
    exact .call i (fun r => (k r).bind f) ih
  | mono _ hle ih =>
    exact .mono ih (ra.seq_mono hle (ra.le_refl c₂))

theorem AdversaryCostLe.map {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    {c : R} {a : AdversaryComp Op O α} (f : α → β) (h : AdversaryCostLe M c a) :
    AdversaryCostLe M c (a.map f) := by
  unfold Comp.map
  have h' := AdversaryCostLe.bind h (fun x => AdversaryCostLe.pure (M := M) (f x))
  rw [ra.seq_zero_right] at h'
  exact h'

theorem ReductionCostLe.bind {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α β : Type}
    {c₁ c₂ : R} {a : ReductionComp Op O S α} {f : α → ReductionComp Op O S β}
    (h₁ : ReductionCostLe M c₁ a) (h₂ : ∀ x, ReductionCostLe M c₂ (f x)) :
    ReductionCostLe M (ra.seq c₁ c₂) (a.bind f) := by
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
paying at most the `ReductionCostLe` budget where state ops are free in `AdversaryCostLe`). -/
theorem adversaryCostLe_lowerState {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} {α : Type}
    (hZeroLe : ∀ x : R, ra.le ra.zero x)
    {c : R} {comp : ReductionComp Op O S α} (s : S) (h : ReductionCostLe M c comp) :
    AdversaryCostLe M c (OracleReduction.lowerState comp s) := by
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
`c_A`, the composed attack `r.applyToAdversary A` costs at most `seq c_init c_A` under `M₁`! -/
theorem oracleReduction_costBound {OpI I₁ I₂ R : Type} [ra : ResourceAlgebra R]
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (M₁ : CostModel OpI I₁ R) (hZeroLe : ∀ x : R, ra.le ra.zero x)
    (r : OracleReduction Op O₁ O₂) (c_init c_step : R)
    (hinit : AdversaryCostLe M₁ c_init r.initialState)
    (hstep : ∀ q₂, ReductionCostLe M₁ c_step (r.queries q₂))
    {Out : Type} (A : AdversaryComp Op O₂ Out) (c_A : R)
    (hA : AdversaryCostLe
      { oracleCost := fun _ => c_step
        randCost := M₁.randCost
        opCost := M₁.opCost
        readCost := M₁.readCost
        writeCost := M₁.writeCost } c_A A) :
    AdversaryCostLe M₁ (ra.seq c_init c_A) (r.applyToAdversary A) := by
  unfold OracleReduction.applyToAdversary OracleReduction.applyToAdversaryWithState
  apply AdversaryCostLe.map
  have hlift : ∀ {α : Type} {c : R} (comp : AdversaryComp Op O₂ α),
      AdversaryCostLe
        { oracleCost := fun _ => c_step
          randCost := M₁.randCost
          opCost := M₁.opCost
          readCost := M₁.readCost
          writeCost := M₁.writeCost } c comp →
      ReductionCostLe M₁ c (r.liftAdversary comp) := by
    intro α c comp hcomp
    induction hcomp with
    | pure a => exact .pure a
    | call i k _ ih =>
      cases i with
      | oracle q₂ => exact ReductionCostLe.bind (hstep q₂) ih
      | rand rd   => exact ReductionCostLe.call (.rand rd) _ ih
      | op p      => exact ReductionCostLe.call (.op p) _ ih
    | mono _ hle ih => exact .mono ih hle
  exact AdversaryCostLe.bind hinit (fun sr => adversaryCostLe_lowerState hZeroLe sr (hlift A hA))

/-- **Cost Composition for Combined Reduction Families (`ReductionFamily.combine`)**:
If every branch `idx` of a compiled reduction family `rf` satisfies the uniform cost budget
`(c_init, c_step)` under `M₁`, then the single compiled attack `(rf.combine hw).applyToAdversary A`
costs at most one uniform index draw (`M₁.randCost (.uniformFin rf.weight)`) plus `seq c_init c_A`! -/
theorem reductionFamily_combine_costBound {OpI I₁ I₂ R : Type} [ra : ResourceAlgebra R]
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (M₁ : CostModel OpI I₁ R) (hZeroLe : ∀ x : R, ra.le ra.zero x)
    (rf : ReductionFamily Op O₁ O₂) (hw : 0 < rf.weight) (c_init c_step : R)
    (hinit : ∀ idx : Fin rf.weight, AdversaryCostLe M₁ c_init (rf.select idx).red.initialState)
    (hstep : ∀ (idx : Fin rf.weight) q₂, ReductionCostLe M₁ c_step ((rf.select idx).red.queries q₂))
    (D : AdversaryComp Op O₂ Bool) (c_D : R)
    (hD : AdversaryCostLe
      { oracleCost := fun _ => c_step
        randCost := M₁.randCost
        opCost := M₁.opCost
        readCost := M₁.readCost
        writeCost := M₁.writeCost } c_D D) :
    AdversaryCostLe M₁ (ra.seq (M₁.randCost (.uniformFin rf.weight hw)) (ra.seq c_init c_D))
      ((rf.combine hw).applyToAdversary D) := by
  rw [ReductionFamily.combine_applyToAdversary_eq]
  refine AdversaryCostLe.call (.rand (.uniformFin rf.weight hw)) _ (fun idx => ?_)
  have hbranch := oracleReduction_costBound M₁ hZeroLe (rf.select idx).red c_init c_step
    (hinit idx) (hstep idx) D c_D hD
  unfold OrientedReduction.applyToAdversary
  split
  · exact AdversaryCostLe.map Bool.not hbranch
  · exact AdversaryCostLe.map id hbranch

/-! ## State-Size-Aware Memory-Tightness Layer -/

/-- Add persistent state-memory silicon area (`cellArea * peakMem`) to an `ATCost`,
so memory-tight reductions (`peakMem = O(1)`) achieve strictly better Bernstein–Lange `AT`
than lazy-table reductions (`peakMem = O(q)`). -/
def ATCost.withMemory (c : ATCost) (peakMem : Nat) (cellArea : Nat := 8) : ATCost :=
  ⟨c.area + cellArea * peakMem, c.time⟩

/-- Monotonicity of `ATCost.withMemory` in both compute cost and peak memory footprint. -/
theorem ATCost.withMemory_mono {c₁ c₂ : ATCost} {m₁ m₂ cellArea : Nat}
    (hc : ResourceAlgebra.le c₁ c₂) (hm : m₁ ≤ m₂) :
    ResourceAlgebra.le (c₁.withMemory m₁ cellArea) (c₂.withMemory m₂ cellArea) :=
  ⟨Nat.add_le_add hc.1 (Nat.mul_le_mul_left cellArea hm), hc.2⟩

/-- Objective state memory footprint (in machine words / field elements) for standard reduction
state types: `Unit = 0`, scalars/group elements = `1`, products add, lists sum their elements. -/
class StateFootprint (S : Type) where
  /-- Word count occupied by a runtime state value `s : S`. -/
  words : S → Nat

instance : StateFootprint Unit where
  words _ := 0

instance : StateFootprint Bool where
  words _ := 1

instance : StateFootprint Nat where
  words _ := 1

instance (n : Nat) : StateFootprint (Fin n) where
  words _ := 1

instance (n : Nat) : StateFootprint (BitVec n) where
  words _ := 1

instance {α β : Type} [fa : StateFootprint α] [fb : StateFootprint β] :
    StateFootprint (α × β) where
  words p := fa.words p.1 + fb.words p.2

instance {α : Type} [fa : StateFootprint α] : StateFootprint (Option α) where
  words
    | none   => 1
    | some a => 1 + fa.words a

instance {α : Type} [fa : StateFootprint α] : StateFootprint (List α) where
  words l := l.foldl (fun acc x => acc + fa.words x) 0

/-- Helper: word count of `x :: xs` equals `words x + words xs`. -/
theorem StateFootprint.words_cons {α : Type} [fa : StateFootprint α] (x : α) (xs : List α) :
    StateFootprint.words (x :: xs) = fa.words x + StateFootprint.words xs := by
  have hfold : ∀ (init : Nat) (l : List α),
      l.foldl (fun acc y => acc + fa.words y) init =
      init + l.foldl (fun acc y => acc + fa.words y) 0 := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + fa.words a), ih (fa.words a), Nat.add_assoc]
  simp only [StateFootprint.words, List.foldl_cons, Nat.zero_add]
  exact hfold (fa.words x) xs

/-- **Trusted State-Memory Universe (`StateShape Atom`)**:
inductive universe of reduction state shapes parameterized by challenge-defined atomic carrier
types `Atom` (e.g., abstract group elements, keys, digests). Because `StateShape.toType` and
`StateShape.words` are defined solely by the trusted framework and challenge specification,
leaderboard submissions cannot forge custom `stateMem := fun _ => 0` functions or hide dynamic
allocations inside an opaque wrapper struct! -/
inductive StateShape (Atom : Type) : Type where
  /-- Zero-word empty state (`Unit`). -/
  | unit   : StateShape Atom
  /-- Single-word Boolean flag (`Bool`). -/
  | bool   : StateShape Atom
  /-- Single-word counter or index (`Nat`). -/
  | nat    : StateShape Atom
  /-- Single-word bounded index (`Fin n`). -/
  | fin    (n : Nat) : StateShape Atom
  /-- Fixed-width bitstring (`BitVec n`, `1` word). -/
  | bitvec (n : Nat) : StateShape Atom
  /-- Challenge-supplied atomic carrier (e.g., a group element `G` or key `Key`). -/
  | atom   (a : Atom) : StateShape Atom
  /-- Product state (`s₁ × s₂`) whose footprint is the sum of both components. -/
  | pair   (s₁ s₂ : StateShape Atom) : StateShape Atom
  /-- Optional state (`Option s`, `1` tag word plus payload when `some`). -/
  | option (s : StateShape Atom) : StateShape Atom
  /-- Dynamic list state (`List s`, sum of element footprints). -/
  | list   (s : StateShape Atom) : StateShape Atom

/-- Interpret a `StateShape Atom` as a concrete Lean `Type` using challenge-supplied `atomType`. -/
def StateShape.toType {Atom : Type} (atomType : Atom → Type) : StateShape Atom → Type
  | .unit       => Unit
  | .bool       => Bool
  | .nat        => Nat
  | .fin n      => Fin n
  | .bitvec n   => BitVec n
  | .atom a     => atomType a
  | .pair s₁ s₂ => s₁.toType atomType × s₂.toType atomType
  | .option s   => Option (s.toType atomType)
  | .list s     => List (s.toType atomType)

/-- Trusted word-count footprint for any value of type `sh.toType atomType`, using challenge-supplied
`atomWords` (cannot be overridden by submissions!). -/
def StateShape.words {Atom : Type} {atomType : Atom → Type} (atomWords : Atom → Nat) :
    (sh : StateShape Atom) → sh.toType atomType → Nat
  | .unit, _          => 0
  | .bool, _          => 1
  | .nat, _           => 1
  | .fin _, _         => 1
  | .bitvec _, _      => 1
  | .atom a, _        => atomWords a
  | .pair s₁ s₂, p    => s₁.words atomWords p.1 + s₂.words atomWords p.2
  | .option _, none   => 1
  | .option s, some x => 1 + s.words atomWords x
  | .list s, l        => l.foldl (fun acc x => acc + s.words atomWords x) 0

/-- Helper: trusted word count of `x :: xs` under `StateShape.list s` equals `words x + words xs`. -/
theorem StateShape.words_list_cons {Atom : Type} {atomType : Atom → Type}
    (atomWords : Atom → Nat) (s : StateShape Atom)
    (x : s.toType atomType) (xs : List (s.toType atomType)) :
    (StateShape.list s).words atomWords (x :: xs) =
      s.words atomWords x + (StateShape.list s).words atomWords xs := by
  have hfold : ∀ (init : Nat) (l : List (s.toType atomType)),
      l.foldl (fun acc y => acc + s.words atomWords y) init =
      init + l.foldl (fun acc y => acc + s.words atomWords y) 0 := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons a rest ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + s.words atomWords a), ih (s.words atomWords a), Nat.add_assoc]
  simp only [StateShape.words, List.foldl_cons, Nat.zero_add]
  exact hfold (s.words atomWords x) xs

/-- Inductive predicate asserting that every terminal `.pure a` of an `AdversaryComp` satisfies `P a`. -/
inductive AdversaryOutputPred {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    {α : Type} (P : α → Prop) : AdversaryComp Op O α → Prop where
  /-- Pure return satisfies `P a`. -/
  | pure {a : α} : P a → AdversaryOutputPred P (.pure a)
  /-- Effect call satisfies `P` on every continuation branch. -/
  | call (i : AdversaryEffect OpI O_I) (k : AdversarySpec Op O i → AdversaryComp Op O α) :
      (∀ r, AdversaryOutputPred P (k r)) → AdversaryOutputPred P (.call i k)

theorem AdversaryOutputPred.bind {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    {α β : Type} {P : α → Prop} {Q : β → Prop}
    {c : AdversaryComp Op O α} {f : α → AdversaryComp Op O β}
    (hc : AdversaryOutputPred P c) (hf : ∀ a, P a → AdversaryOutputPred Q (f a)) :
    AdversaryOutputPred Q (c.bind f) := by
  induction hc with
  | pure hp => exact hf _ hp
  | call i k _ ih => exact .call i (fun r => (k r).bind f) ih

theorem AdversaryOutputPred.map {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    {α β : Type} {P : α → Prop} {Q : β → Prop} {g : α → β} {c : AdversaryComp Op O α}
    (hc : AdversaryOutputPred P c) (hg : ∀ a, P a → Q (g a)) :
    AdversaryOutputPred Q (c.map g) :=
  hc.bind (fun _ hp => .pure (hg _ hp))

/-- Inductive peak-memory safety judgment for a `ReductionComp`:
starting from state `s`, every `.setState s'` writes a state with `mem s' ≤ peak` and every
terminal execution state satisfies `InvPost`. -/
inductive ReductionStateSafe {OpI O_I S : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (mem : S → Nat) (InvPost : S → Prop) (peak : Nat) :
    {α : Type} → ReductionComp Op O S α → S → Prop where
  /-- Pure return at state `s` requires `InvPost s`. -/
  | pure {α : Type} (a : α) {s : S} : InvPost s → ReductionStateSafe mem InvPost peak (.pure a) s
  /-- Oracle query preserves state `s` and continues safely on all answers. -/
  | oracle {α : Type} (q : O_I) (k : O q → ReductionComp Op O S α) {s : S} :
      (∀ r, ReductionStateSafe mem InvPost peak (k r) s) →
      ReductionStateSafe mem InvPost peak (.call (.oracle q) k) s
  /-- Random draw preserves state `s` and continues safely on all outcomes. -/
  | rand {α : Type} (rd : RandOp) (k : RandSpec rd → ReductionComp Op O S α) {s : S} :
      (∀ x, ReductionStateSafe mem InvPost peak (k x) s) →
      ReductionStateSafe mem InvPost peak (.call (.rand rd) k) s
  /-- Primitive op preserves state `s` and continues safely on all results. -/
  | op {α : Type} (p : OpI) (k : Op p → ReductionComp Op O S α) {s : S} :
      (∀ y, ReductionStateSafe mem InvPost peak (k y) s) →
      ReductionStateSafe mem InvPost peak (.call (.op p) k) s
  /-- Reading local state feeds `s` and continues safely at `s`. -/
  | getState {α : Type} (k : S → ReductionComp Op O S α) {s : S} :
      ReductionStateSafe mem InvPost peak (k s) s →
      ReductionStateSafe mem InvPost peak (.call .getState k) s
  /-- Writing local state `s'` requires `mem s' ≤ peak` and continues safely at `s'`. -/
  | setState {α : Type} (s' : S) (k : Unit → ReductionComp Op O S α) {s : S} :
      mem s' ≤ peak →
      ReductionStateSafe mem InvPost peak (k ()) s' →
      ReductionStateSafe mem InvPost peak (.call (.setState s') k) s

/-- Weakening of `ReductionStateSafe` in both the peak memory bound and post-invariant. -/
theorem ReductionStateSafe.mono {OpI O_I S α : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    {mem : S → Nat} {Inv₁ Inv₂ : S → Prop} {p₁ p₂ : Nat}
    {c : ReductionComp Op O S α} {s : S}
    (h : ReductionStateSafe mem Inv₁ p₁ c s)
    (hp : p₁ ≤ p₂) (hInv : ∀ st, Inv₁ st → Inv₂ st) :
    ReductionStateSafe mem Inv₂ p₂ c s := by
  induction h with
  | pure a hs => exact .pure a (hInv _ hs)
  | oracle q k _ ih => exact .oracle q k ih
  | rand rd k _ ih => exact .rand rd k ih
  | op p k _ ih => exact .op p k ih
  | getState k _ ih => exact .getState k ih
  | setState s' k hle _ ih => exact .setState s' k (Nat.le_trans hle hp) ih

/-- Sequential composition for `ReductionStateSafe` across `Comp.bind`. -/
theorem ReductionStateSafe.bind {OpI O_I S α β : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    {mem : S → Nat} {InvMid InvPost : S → Prop} {peak : Nat}
    {c : ReductionComp Op O S α} {f : α → ReductionComp Op O S β} {s : S}
    (hc : ReductionStateSafe mem InvMid peak c s)
    (hf : ∀ a s', InvMid s' → ReductionStateSafe mem InvPost peak (f a) s') :
    ReductionStateSafe mem InvPost peak (c.bind f) s := by
  induction hc with
  | pure a hs => exact hf a _ hs
  | oracle q k _ ih => exact .oracle q (fun r => (k r).bind f) ih
  | rand rd k _ ih => exact .rand rd (fun x => (k x).bind f) ih
  | op p k _ ih => exact .op p (fun y => (k y).bind f) ih
  | getState k _ ih => exact .getState (fun st => (k st).bind f) ih
  | setState s' k hle _ ih => exact .setState s' (fun u => (k u).bind f) hle ih

/-- **Unbounded Memory-Tightness Certificate (`OracleReduction.PeakStateLe`)**:
certifies that an `OracleReduction` maintains an invariant `Inv` such that every reachable state
(initial, intermediate, and final) occupies at most `peak` words under `mem`, regardless of how
many queries the adversary makes! -/
structure OracleReduction.PeakStateLe {OpI I₁ I₂ : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (mem : r.stateType → Nat) (peak : Nat) : Type where
  /-- State invariant preserved across all queries. -/
  Inv : r.stateType → Prop
  /-- Every state satisfying `Inv` uses at most `peak` words. -/
  inv_mem : ∀ s, Inv s → mem s ≤ peak
  /-- `initialState` always terminates in a state satisfying `Inv`. -/
  init_inv : AdversaryOutputPred Inv r.initialState
  /-- Every query handler preserves `Inv` and never writes a state exceeding `peak` words. -/
  step_safe : ∀ q₂ s, Inv s → ReductionStateSafe mem Inv peak (r.queries q₂) s

/-- **Unbounded Memory-Tightness Composition Theorem**:
if `r` has `PeakStateLe mem peak`, then for **EVERY** adversary `A` (arbitrary query count!) and
every initial state `s` satisfying `Inv`, `r.liftAdversary A` preserves `Inv` and never exceeds
`peak` memory words! -/
theorem OracleReduction.PeakStateLe.liftAdversary_safe {OpI I₁ I₂ Out : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {r : OracleReduction Op O₁ O₂} {mem : r.stateType → Nat} {peak : Nat}
    (h : r.PeakStateLe mem peak) (A : AdversaryComp Op O₂ Out)
    (s : r.stateType) (hs : h.Inv s) :
    ReductionStateSafe mem h.Inv peak (r.liftAdversary A) s := by
  induction A generalizing s with
  | pure a => exact .pure a hs
  | call i k ih =>
    cases i with
    | oracle q₂ => exact ReductionStateSafe.bind (h.step_safe q₂ s hs) (fun res s' hs' => ih res s' hs')
    | rand rd   => exact .rand rd _ (fun x => ih x s hs)
    | op p      => exact .op p _ (fun y => ih y s hs)

/-- **Query-Bounded Peak Memory Certificate (`OracleReduction.PeakStateLeBounded`)**:
certifies that an `OracleReduction` uses at most `peakAt k` words after `k` queries (capturing
both $O(1)$ memory-tight reductions and $O(q)$ lazy-table reductions like Feistel or GGM!). -/
structure OracleReduction.PeakStateLeBounded {OpI I₁ I₂ : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (mem : r.stateType → Nat) (peakAt : Nat → Nat) : Type where
  /-- Monotonicity of the peak-memory growth function `peakAt`. -/
  peakAt_mono : ∀ {a b}, a ≤ b → peakAt a ≤ peakAt b
  /-- Step-indexed state invariant holding after `k` queries. -/
  Inv : Nat → r.stateType → Prop
  /-- Every state satisfying `Inv k` occupies at most `peakAt k` words. -/
  inv_mem : ∀ k s, Inv k s → mem s ≤ peakAt k
  /-- `initialState` terminates in a state satisfying `Inv 0`. -/
  init_inv : AdversaryOutputPred (Inv 0) r.initialState
  /-- Query handler transitions `Inv k` to `Inv (k + 1)` without exceeding `peakAt (k + 1)` words. -/
  step_safe : ∀ k q₂ s, Inv k s →
    ReductionStateSafe mem (Inv (k + 1)) (peakAt (k + 1)) (r.queries q₂) s

/-- Any $O(1)$ memory-tight `PeakStateLe` immediately yields a constant `PeakStateLeBounded`. -/
def OracleReduction.PeakStateLe.toBounded {OpI I₁ I₂ : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {r : OracleReduction Op O₁ O₂} {mem : r.stateType → Nat} {peak : Nat}
    (h : r.PeakStateLe mem peak) :
    r.PeakStateLeBounded mem (fun _ => peak) where
  peakAt_mono _ := Nat.le_refl peak
  Inv _ s       := h.Inv s
  inv_mem _     := h.inv_mem
  init_inv      := h.init_inv
  step_safe _   := h.step_safe

/-- **Query-Bounded Peak Memory Composition Theorem**:
if `r` satisfies `PeakStateLeBounded mem peakAt`, then against any `q`-query adversary `A`
starting from `Inv k s`, `r.liftAdversary A` terminates in `Inv m` for some `m ≤ k + q` and
never writes a state exceeding `peakAt (k + q)` words! -/
theorem OracleReduction.PeakStateLeBounded.liftAdversary_safe {OpI I₁ I₂ Out : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {r : OracleReduction Op O₁ O₂} {mem : r.stateType → Nat} {peakAt : Nat → Nat}
    (h : r.PeakStateLeBounded mem peakAt) (q k : Nat)
    (A : AdversaryComp Op O₂ Out) (hA : AdversaryQueryLe (.ofNat q) A)
    (s : r.stateType) (hs : h.Inv k s) :
    ReductionStateSafe mem (fun s' => ∃ m, m ≤ k + q ∧ h.Inv m s') (peakAt (k + q))
      (r.liftAdversary A) s := by
  induction q generalizing k A s with
  | zero =>
    induction A with
    | pure a => exact .pure a ⟨k, Nat.le_refl k, hs⟩
    | call i cont ihc =>
      cases i with
      | oracle q₂ => exact False.elim (Comp.QueryLe.no_call_zero rfl hA)
      | rand rd =>
        exact .rand rd _ (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hA x))
      | op p =>
        exact .op p _ (fun y => ihc y (Comp.QueryLe.inv_call_false rfl hA y))
  | succ q' ih =>
    induction A with
    | pure a => exact .pure a ⟨k, Nat.le_add_right k (q' + 1), hs⟩
    | call i cont ihc =>
      cases i with
      | oracle q₂ =>
        have hstep := (h.step_safe k q₂ s hs).mono
          (h.peakAt_mono (show k + 1 ≤ k + (q' + 1) by omega))
          (fun _ hs' => hs')
        refine ReductionStateSafe.bind hstep (fun res s' hs' => ?_)
        have hsub := ih (k + 1) (cont res) (Comp.QueryLe.inv_call_true rfl hA res) s' hs'
        have heq : k + 1 + q' = k + (q' + 1) := by omega
        rw [heq] at hsub
        exact hsub
      | rand rd =>
        exact .rand rd _ (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hA x))
      | op p =>
        exact .op p _ (fun y => ihc y (Comp.QueryLe.inv_call_false rfl hA y))

end ConstructiveReductions
