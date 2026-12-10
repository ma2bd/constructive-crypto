import ConstructiveReductions.Semantics.Game

/-!
# Observational Equivalence, Statistical Closeness, and State Abstraction (`ObsClose`)

Unifies Hopscotch's exact observational equivalence (`ObsEq`, `ObsEqBounded`) with
quantitative statistical closeness (`ObsClose δ`) and provides:
- Deterministic state abstraction (`CorrectAbstraction`)
- Probabilistic (bind) state abstraction (`CorrectAbstractionBind`, for eager vs. lazy sampling)
- Valuation-bounded and indexed-bounded abstractions (`CorrectAbstractionBound`, `CorrectAbstractionBounded`)
- Per-query statistical coupling (`StatisticalCoupling`, yielding birthday/switching bounds `∑ ε_k`)
-/

namespace ConstructiveReductions

/-- Statistical closeness: every adversary making at most `q_b` oracle queries distinguishes
`o₁` from `o₂` with advantage at most `δ`. -/
def ObsClose {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O) (q_b : ENat) (δ : Rat) : Prop :=
  ∀ {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op) (D : AdversaryComp Op O Bool),
    AdversaryQueryLe q_b D → unsignedAdvantage evalOp D o₁ o₂ ≤ δ

/-- Exact observational equivalence up to `q_b` queries (`δ = 0`). -/
abbrev ObsEqBounded {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O) (q_b : ENat) : Prop :=
  ObsClose o₁ o₂ q_b 0

/-- Unbounded exact observational equivalence (`q_b = top`, `δ = 0`). -/
abbrev ObsEq {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O) : Prop :=
  ObsClose o₁ o₂ .top 0

namespace ObsClose

theorem refl {I : Type} {O : OracleSpec I} (o : OracleImpl O) (q_b : ENat) :
    ObsClose o o q_b 0 := by
  intro _ _ evalOp D _
  simp only [unsignedAdvantage, advSigned_refl, Rat.abs]
  grind

theorem symm {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} {q_b : ENat} {δ : Rat}
    (h : ObsClose o₁ o₂ q_b δ) : ObsClose o₂ o₁ q_b δ := by
  intro _ _ evalOp D hD
  have h1 := h evalOp D hD
  unfold unsignedAdvantage at h1 ⊢
  rw [signedAdvantage_symm, rat_abs_neg] at h1
  exact h1

theorem mono_queries {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    {q₁ q₂ : ENat} {δ : Rat} (h : ObsClose o₁ o₂ q₂ δ) (hle : q₁ ≤ q₂) :
    ObsClose o₁ o₂ q₁ δ :=
  fun evalOp D hD => h evalOp D (Comp.QueryLe.mono hD hle)

theorem mono_delta {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    {q_b : ENat} {δ₁ δ₂ : Rat} (h : ObsClose o₁ o₂ q_b δ₁) (hle : δ₁ ≤ δ₂) :
    ObsClose o₁ o₂ q_b δ₂ :=
  fun evalOp D hD => by have := h evalOp D hD; grind

theorem trans {I : Type} {O : OracleSpec I} {o₁ o₂ o₃ : OracleImpl O}
    {q_b : ENat} {δ₁ δ₂ : Rat}
    (h₁ : ObsClose o₁ o₂ q_b δ₁) (h₂ : ObsClose o₂ o₃ q_b δ₂) :
    ObsClose o₁ o₃ q_b (δ₁ + δ₂) := by
  intro _ _ evalOp D hD
  unfold unsignedAdvantage
  rw [signedAdvantage_trans evalOp D o₁ o₂ o₃]
  have htri := rat_abs_add_le (signedAdvantage evalOp D o₁ o₂) (signedAdvantage evalOp D o₂ o₃)
  have hb₁ := h₁ evalOp D hD
  have hb₂ := h₂ evalOp D hD
  unfold unsignedAdvantage at hb₁ hb₂
  grind

theorem of_obsEq {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (h : ObsEq o₁ o₂) (q_b : ENat) : ObsClose o₁ o₂ q_b 0 :=
  mono_queries h (ENat.le_top q_b)

/-- If two oracles produce identical output distributions for every adversary, they are `ObsEq`. -/
theorem of_run_eq {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (h : ∀ {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op) (D : AdversaryComp Op O Bool),
      AdversaryComp.run evalOp D o₁ = AdversaryComp.run evalOp D o₂) :
    ObsEq o₁ o₂ := by
  intro _ _ evalOp D _
  unfold unsignedAdvantage signedAdvantage
  rw [h evalOp D]
  simp only [Rat.abs]
  grind

end ObsClose

/-! ### Probabilistic & Deterministic State Abstraction -/

/-- Apply `f : S₁ → S₂` to the second component of a pair. -/
def mapSecond {α S₁ S₂ : Type} (f : S₁ → S₂) (p : α × S₁) : α × S₂ :=
  (p.1, f p.2)

/-- Apply probabilistic map `f : S₁ → Dist S₂` to the second component of a pair. -/
def bindSecond {α S₁ S₂ : Type} (f : S₁ → Dist S₂) (p : α × S₁) : Dist (α × S₂) :=
  (f p.2).map (fun s₂ => (p.1, s₂))

/-- Deterministic forward state abstraction between `o₁` and `o₂`. -/
def CorrectAbstraction {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O)
    (f : o₁.stateType → o₂.stateType) : Prop :=
  o₁.initialState.map f = o₂.initialState ∧
  ∀ (q : I) (s : o₁.stateType),
    (o₁.queries q s).map (mapSecond f) = o₂.queries q (f s)

/-- Probabilistic (bind) forward state abstraction between `o₁` and `o₂`
(handles lazy vs. eager random sampling). -/
def CorrectAbstractionBind {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O)
    (f : o₁.stateType → Dist o₂.stateType) : Prop :=
  o₁.initialState.bind f = o₂.initialState ∧
  ∀ (q : I) (s : o₁.stateType),
    (o₁.queries q s).bind (bindSecond f) = (f s).bind (o₂.queries q)

/-- Core inductive commutation for probabilistic state abstraction on arbitrary `AdversaryComp`. -/
theorem correctAbstractionBind_evalAdvState {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) (o₁ o₂ : OracleImpl O) (f : o₁.stateType → Dist o₂.stateType)
    (hstep : ∀ (q : I) (s : o₁.stateType),
      (o₁.queries q s).bind (bindSecond f) = (f s).bind (o₂.queries q))
    {Out : Type} (A : AdversaryComp Op O Out) (s₁ : o₁.stateType) :
    (OracleReduction.evalAdversaryState evalOp o₁.queries A s₁).bind (bindSecond f) =
    (f s₁).bind (OracleReduction.evalAdversaryState evalOp o₂.queries A) := by
  induction A generalizing s₁ with
  | pure a =>
    simp only [OracleReduction.evalAdversaryState, Dist.pure_bind, bindSecond, Dist.map]
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [OracleReduction.evalAdversaryState, Dist.bind_assoc]
      have h1 : (o₁.queries q₁ s₁).bind (fun p =>
          (OracleReduction.evalAdversaryState evalOp o₁.queries (k p.1) p.2).bind (bindSecond f)) =
          (o₁.queries q₁ s₁).bind (fun p =>
            (f p.2).bind (OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1))) := by
        apply congrArg (Dist.bind (o₁.queries q₁ s₁))
        funext p; exact ih p.1 p.2
      rw [h1]
      have h2 : (o₁.queries q₁ s₁).bind (fun p =>
          (f p.2).bind (OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1))) =
          ((o₁.queries q₁ s₁).bind (bindSecond f)).bind
            (fun p => OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1) p.2) := by
        simp only [bindSecond, Dist.bind_assoc, Dist.bind_map]
      rw [h2, hstep q₁ s₁, Dist.bind_assoc]
    | rand r =>
      simp only [OracleReduction.evalAdversaryState, Dist.bind_assoc]
      have h1 : (RandSpec.toDist r).bind (fun x =>
          (OracleReduction.evalAdversaryState evalOp o₁.queries (k x) s₁).bind (bindSecond f)) =
          (RandSpec.toDist r).bind (fun x =>
            (f s₁).bind (OracleReduction.evalAdversaryState evalOp o₂.queries (k x))) := by
        apply congrArg (Dist.bind (RandSpec.toDist r))
        funext x; exact ih x s₁
      rw [h1]
      exact Dist.bind_comm (RandSpec.toDist r) (f s₁) _
    | op p => exact ih (evalOp p) s₁

/-- Probabilistic state abstraction implies full observational equivalence `ObsEq`. -/
theorem obsEq_of_correctAbstractionBind {I : Type} {O : OracleSpec I}
    (o₁ o₂ : OracleImpl O) (f : o₁.stateType → Dist o₂.stateType)
    (h : CorrectAbstractionBind o₁ o₂ f) :
    ObsEq o₁ o₂ := by
  apply ObsClose.of_run_eq
  intro OpI Op evalOp D
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
  rw [← h.1, Dist.bind_assoc]
  have h1 : o₁.initialState.bind (fun s₁ =>
      (f s₁).bind (fun s₂ => OracleReduction.evalAdversaryState evalOp o₂.queries D s₂)) =
      o₁.initialState.bind (fun s₁ =>
        (OracleReduction.evalAdversaryState evalOp o₁.queries D s₁).bind (bindSecond f)) := by
    apply congrArg (Dist.bind o₁.initialState)
    funext s₁
    exact (correctAbstractionBind_evalAdvState evalOp o₁ o₂ f h.2 D s₁).symm
  rw [h1]
  simp only [Dist.map_bind, bindSecond, Dist.map_map]
  apply congrArg (Dist.bind o₁.initialState)
  funext s₁
  simp only [Dist.map]
  apply congrArg (Dist.bind _)
  funext p
  rw [Dist.bind_const]

/-- Deterministic state abstraction implies full observational equivalence `ObsEq`. -/
theorem obsEq_of_correctAbstraction {I : Type} {O : OracleSpec I}
    (o₁ o₂ : OracleImpl O) (f : o₁.stateType → o₂.stateType)
    (h : CorrectAbstraction o₁ o₂ f) :
    ObsEq o₁ o₂ := by
  apply obsEq_of_correctAbstractionBind o₁ o₂ (fun s => Dist.pure (f s))
  refine ⟨h.1, fun q s => ?_⟩
  simp only [Dist.pure_bind]
  exact h.2 q s

/-! ### Bounded State Abstraction (for Query-Bounded Hops like `OTS → IND-CPA-Pub`) -/

/-- Indexed bounded state abstraction (matching Hopscotch's `correctAbstractionB`):
`f k : S₁ → S₂` with `k` counting remaining allowed queries down from `b`. -/
def CorrectAbstractionBounded {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O)
    (f : Nat → o₁.stateType → o₂.stateType) (b : Nat) : Prop :=
  o₁.initialState.map (f b) = o₂.initialState ∧
  ∀ (q : I) (k : Nat), k < b → ∀ (s : o₁.stateType),
    (o₁.queries q s).map (mapSecond (f k)) = o₂.queries q (f (k + 1) s) ∨
    (o₁.queries q s).map (mapSecond (f (k + 1))) = o₂.queries q (f (k + 1) s)

/-- Core inductive lemma for indexed bounded abstraction. -/
theorem correctAbstractionBounded_evalAdversaryState {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) (o₁ o₂ : OracleImpl O) (f : Nat → o₁.stateType → o₂.stateType)
    (b : Nat)
    (hstep : ∀ (q : I) (k : Nat), k < b → ∀ (s : o₁.stateType),
      (o₁.queries q s).map (mapSecond (f k)) = o₂.queries q (f (k + 1) s) ∨
      (o₁.queries q s).map (mapSecond (f (k + 1))) = o₂.queries q (f (k + 1) s))
    {Out : Type} (n : Nat) (hnb : n ≤ b) (k : Nat) (hnk : n ≤ k) (hkb : k ≤ b)
    (A : AdversaryComp Op O Out) (hA : AdversaryQueryLe (.ofNat n) A) (s₁ : o₁.stateType) :
    (OracleReduction.evalAdversaryState evalOp o₁.queries A s₁).map Prod.fst =
    (OracleReduction.evalAdversaryState evalOp o₂.queries A (f k s₁)).map Prod.fst := by
  induction n generalizing k A s₁ with
  | zero =>
    induction A with
    | pure a => rfl
    | call i cont ihc =>
      cases i with
      | oracle q₁ => exact False.elim (Comp.QueryLe.no_call_zero rfl hA)
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
        apply congrArg (Dist.bind (RandSpec.toDist r))
        funext x; exact ihc x (Comp.QueryLe.inv_call_false rfl hA x)
      | op p => exact ihc (evalOp p) (Comp.QueryLe.inv_call_false rfl hA (evalOp p))
  | succ m ihm =>
    induction A with
    | pure a => rfl
    | call i cont ihc =>
      cases i with
      | oracle q₁ =>
        have hsub := Comp.QueryLe.inv_call_true rfl hA
        have hkpos : 0 < k := by omega
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hk'lt : k' < b := by omega
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
        rcases hstep q₁ k' hk'lt s₁ with hdrop | hkeep
        · rw [← hdrop, Dist.bind_map]
          apply congrArg (Dist.bind (o₁.queries q₁ s₁))
          funext p
          exact ihm (by omega) k' (by omega) (by omega) (cont p.1) (hsub p.1) p.2
        · rw [← hkeep, Dist.bind_map]
          apply congrArg (Dist.bind (o₁.queries q₁ s₁))
          funext p
          exact ihm (by omega) (k' + 1) (by omega) (by omega) (cont p.1) (hsub p.1) p.2
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
        apply congrArg (Dist.bind (RandSpec.toDist r))
        funext x; exact ihc x (Comp.QueryLe.inv_call_false rfl hA x)
      | op p => exact ihc (evalOp p) (Comp.QueryLe.inv_call_false rfl hA (evalOp p))

/-- Indexed bounded state abstraction implies `ObsEqBounded o₁ o₂ b`. -/
theorem obsEqBounded_of_correctAbstractionBounded {I : Type} {O : OracleSpec I}
    (o₁ o₂ : OracleImpl O) (f : Nat → o₁.stateType → o₂.stateType) (b : Nat)
    (h : CorrectAbstractionBounded o₁ o₂ f b) :
    ObsEqBounded o₁ o₂ (.ofNat b) := by
  intro OpI Op evalOp D hD
  unfold unsignedAdvantage signedAdvantage
  have hrun : AdversaryComp.run evalOp D o₁ = AdversaryComp.run evalOp D o₂ := by
    simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
    rw [← h.1, Dist.bind_map, Dist.map_bind, Dist.map_bind]
    apply congrArg (Dist.bind o₁.initialState)
    funext s₁
    exact correctAbstractionBounded_evalAdversaryState evalOp o₁ o₂ f b h.2 b (Nat.le_refl b) b (Nat.le_refl b) (Nat.le_refl b) D hD s₁
  rw [hrun]
  simp only [Rat.abs]
  grind

/-! ### Quantitative Statistical Coupling Abstraction (`ObsClose δ`) -/

/-- A step-indexed statistical coupling between `o₁` and `o₂` with invariant `good` and
per-query failure probability bound `ε : Nat → Rat`:
- `init` couples `o₁.initialState` and `o₂.initialState` such that `good` holds with probability `1`
  (or fails with probability at most `ε₀`),
- On query `q` from `(s₁, s₂)`, `step q s₁ s₂` couples `o₁.queries q s₁` and `o₂.queries q s₂`,
  and whenever `good s₁ s₂ = true` and `k` queries remain (`k > 0`), the probability that
  outputs differ or `good` breaks is at most `ε k`. -/
structure StatisticalCoupling {I : Type} {O : OracleSpec I}
    (o₁ o₂ : OracleImpl O) where
  /-- Invariant relating coupled states of `o₁` and `o₂`. -/
  good   : o₁.stateType → o₂.stateType → Bool
  /-- Joint initial distribution over `(o₁.stateType × o₂.stateType)`. -/
  init   : Dist (o₁.stateType × o₂.stateType)
  /-- First marginal of `init` equals `o₁.initialState`. -/
  init_fst : init.map Prod.fst = o₁.initialState
  /-- Second marginal of `init` equals `o₂.initialState`. -/
  init_snd : init.map Prod.snd = o₂.initialState
  /-- Upper bound on the probability that `good` fails at initialization. -/
  init_err : Rat
  /-- Proof that `good` fails at initialization with probability at most `init_err`. -/
  init_good : Dist.probEvent init (fun p => !good p.1 p.2) ≤ init_err
  /-- Joint per-query transition coupling `o₁.queries q s₁` and `o₂.queries q s₂`. -/
  step   : (q : I) → o₁.stateType → o₂.stateType →
           Dist ((O q × o₁.stateType) × (O q × o₂.stateType))
  /-- First marginal of `step` equals `o₁.queries q s₁`. -/
  step_fst : ∀ q s₁ s₂, (step q s₁ s₂).map Prod.fst = o₁.queries q s₁
  /-- Second marginal of `step` equals `o₂.queries q s₂`. -/
  step_snd : ∀ q s₁ s₂, (step q s₁ s₂).map Prod.snd = o₂.queries q s₂
  /-- Per-query statistical divergence upper bound. -/
  step_err : Rat
  /-- Non-negativity of `step_err`. -/
  step_err_nonneg : 0 ≤ step_err
  /-- From any `good` state pair, any `[0, 1]`-valued test vanishing when outputs agree and `good` holds has expectation at most `step_err`. -/
  step_good : ∀ q s₁ s₂, good s₁ s₂ = true →
    ∀ (f : (O q × o₁.stateType) × (O q × o₂.stateType) → Rat),
      (∀ p, 0 ≤ f p) →
      (∀ p, f p ≤ 1) →
      (∀ p, p.1.1 = p.2.1 → good p.1.2 p.2.2 = true → f p = 0) →
      (step q s₁ s₂).expect f ≤ step_err

/-- Core induction for `StatisticalCoupling`: for any `n`-query distinguisher `D`,
if `good s₁ s₂ = true` then `|Pr[D(s₁)=1] - Pr[D(s₂)=1]| ≤ n * step_err`. -/
theorem statisticalCoupling_core {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (C : StatisticalCoupling o₁ o₂)
    (n : Nat) (D : AdversaryComp Op O Bool) (hD : AdversaryQueryLe (.ofNat n) D)
    (s₁ : o₁.stateType) (s₂ : o₂.stateType) (hgood : C.good s₁ s₂ = true) :
    (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D s₁).map Prod.fst) -
     Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D s₂).map Prod.fst)).abs ≤
    (n : Rat) * C.step_err := by
  induction n generalizing D s₁ s₂ with
  | zero =>
    induction D with
    | pure b =>
      simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.probBool_pure, Rat.abs]
      grind
    | call i cont ihc =>
      cases i with
      | oracle q₁ => exact False.elim (Comp.QueryLe.no_call_zero rfl hD)
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← Dist.expect_sub]
        have h1 := Dist.abs_expect_le (RandSpec.toDist r) (fun x =>
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst))
        have h2 : (RandSpec.toDist r).expect (fun x =>
            (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
             Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst)).abs) ≤
            (RandSpec.toDist r).expect (fun _ => ((0 : Nat) : Rat) * C.step_err) :=
          Dist.expect_mono _ _ _ (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hD x))
        rw [Dist.expect_const] at h2
        grind
      | op p => exact ihc (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))
  | succ m ihm =>
    induction D with
    | pure b =>
      simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.probBool_pure, Rat.abs]
      have hnn := Rat.mul_nonneg (rat_natCast_nonneg (m + 1)) C.step_err_nonneg
      grind
    | call i cont ihc =>
      cases i with
      | oracle q₁ =>
        have hsub := Comp.QueryLe.inv_call_true rfl hD
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← C.step_fst q₁ s₁ s₂, ← C.step_snd q₁ s₁ s₂, Dist.expect_map, Dist.expect_map,
            ← Dist.expect_sub]
        let diff : (O q₁ × o₁.stateType) × (O q₁ × o₂.stateType) → Rat := fun p =>
          (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst) -
           Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)).abs
        have htri : (Dist.expect (C.step q₁ s₁ s₂) fun p =>
              Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst) -
              Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)).abs ≤
            (C.step q₁ s₁ s₂).expect diff := Dist.abs_expect_le _ _
        -- Split `diff p` into good-case (`≤ m * step_err`) + bad-case excess (`≤ 1`)
        let excess : (O q₁ × o₁.stateType) × (O q₁ × o₂.stateType) → Rat := fun p =>
          if diff p ≤ (m : Rat) * C.step_err then 0 else diff p
        have hex_nn : ∀ p, 0 ≤ excess p := fun p => by
          dsimp [excess]; split
          · grind
          · exact rat_abs_nonneg _
        have hex_le1 : ∀ p, excess p ≤ 1 := fun p => by
          dsimp [excess]; split
          · grind
          · dsimp [diff]
            have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst)
            have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst)
            have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)
            have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)
            rw [rat_abs_le_iff]; grind
        have hex_zero : ∀ p, p.1.1 = p.2.1 → C.good p.1.2 p.2.2 = true → excess p = 0 := by
          intro p hout hgp
          dsimp [excess]
          have hbound : diff p ≤ (m : Rat) * C.step_err := by
            dsimp [diff]
            rw [hout]
            exact ihm (cont p.2.1) (hsub p.2.1) p.1.2 p.2.2 hgp
          simp only [hbound, ↓reduceIte]
        have hdiff_le : ∀ p, diff p ≤ excess p + (m : Rat) * C.step_err := by
          intro p
          dsimp [excess]
          split
          · next hle => grind
          · next hnle =>
            have hnn := Rat.mul_nonneg (rat_natCast_nonneg m) C.step_err_nonneg
            grind
        have hExpLe : (C.step q₁ s₁ s₂).expect diff ≤
            (C.step q₁ s₁ s₂).expect excess + (m : Rat) * C.step_err := by
          have h1 := Dist.expect_mono (C.step q₁ s₁ s₂) diff
            (fun p => excess p + (m : Rat) * C.step_err) hdiff_le
          rw [Dist.expect_add, Dist.expect_const] at h1
          exact h1
        have hExBound : (C.step q₁ s₁ s₂).expect excess ≤ C.step_err :=
          C.step_good q₁ s₁ s₂ hgood excess hex_nn hex_le1 hex_zero
        have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
        rw [hcast]
        grind
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← Dist.expect_sub]
        have h1 := Dist.abs_expect_le (RandSpec.toDist r) (fun x =>
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst))
        have h2 : (RandSpec.toDist r).expect (fun x =>
            (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
             Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst)).abs) ≤
            (RandSpec.toDist r).expect (fun _ => ((m + 1 : Nat) : Rat) * C.step_err) :=
          Dist.expect_mono _ _ _ (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hD x))
        rw [Dist.expect_const] at h2
        grind
      | op p => exact ihc (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))

/-- A `StatisticalCoupling` between `o₁` and `o₂` proves `ObsClose o₁ o₂ q (init_err + q * step_err)`. -/
theorem obsClose_of_statisticalCoupling {I : Type} {O : OracleSpec I}
    {o₁ o₂ : OracleImpl O} (C : StatisticalCoupling o₁ o₂) (q : Nat) :
    ObsClose o₁ o₂ (.ofNat q) (C.init_err + (q : Rat) * C.step_err) := by
  intro OpI Op evalOp D hD
  unfold unsignedAdvantage signedAdvantage
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    Dist.map_bind, Dist.probBool_bind]
  rw [← C.init_fst, ← C.init_snd, Dist.expect_map, Dist.expect_map, ← Dist.expect_sub]
  have htri := Dist.abs_expect_le C.init (fun p =>
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst))
  have hpoint : ∀ p : o₁.stateType × o₂.stateType,
      (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
       Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)).abs ≤
      (if !C.good p.1 p.2 then (1 : Rat) else 0) + (q : Rat) * C.step_err := by
    intro p
    cases hg : C.good p.1 p.2
    · simp only [Bool.not_false, ↓reduceIte]
      have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst)
      have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst)
      have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)
      have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)
      have hnn := Rat.mul_nonneg (rat_natCast_nonneg q) C.step_err_nonneg
      have habs : (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)).abs ≤ 1 := by
        rw [rat_abs_le_iff]; grind
      grind
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcore := statisticalCoupling_core evalOp C q D hD p.1 p.2 hg
      grind
  have hexp := Dist.expect_mono C.init _ _ hpoint
  rw [Dist.expect_add, Dist.expect_const] at hexp
  have hinit := C.init_good
  unfold Dist.probEvent at hinit
  grind

/-- When a `StatisticalCoupling` has zero per-query error (`C.step_err = 0`), the statistical
closeness bound `C.init_err` holds for **unbounded** queries (`ENat.top`). -/
theorem obsClose_top_of_statisticalCoupling {I : Type} {O : OracleSpec I}
    {o₁ o₂ : OracleImpl O} (C : StatisticalCoupling o₁ o₂) (hstep0 : C.step_err = 0) :
    ObsClose o₁ o₂ .top C.init_err := by
  have hcore : ∀ {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op)
      (D : AdversaryComp Op O Bool) (s₁ : o₁.stateType) (s₂ : o₂.stateType),
      C.good s₁ s₂ = true →
      (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D s₁).map Prod.fst) -
       Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D s₂).map Prod.fst)).abs ≤ 0 := by
    intro OpI Op evalOp D
    induction D with
    | pure b =>
      intro s₁ s₂ _
      simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.probBool_pure, Rat.abs]
      grind
    | call i cont ihc =>
      intro s₁ s₂ hgood
      cases i with
      | oracle q₁ =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← C.step_fst q₁ s₁ s₂, ← C.step_snd q₁ s₁ s₂, Dist.expect_map, Dist.expect_map,
            ← Dist.expect_sub]
        let diff : (O q₁ × o₁.stateType) × (O q₁ × o₂.stateType) → Rat := fun p =>
          (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst) -
           Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)).abs
        have htri := Dist.abs_expect_le (C.step q₁ s₁ s₂) (fun p =>
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst) -
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst))
        have hdiff_nn : ∀ p, 0 ≤ diff p := fun _ => rat_abs_nonneg _
        have hdiff_le1 : ∀ p, diff p ≤ 1 := fun p => by
          dsimp [diff]
          have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst)
          have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst)
          have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)
          have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)
          rw [rat_abs_le_iff]; grind
        have hdiff_zero : ∀ p, p.1.1 = p.2.1 → C.good p.1.2 p.2.2 = true → diff p = 0 := by
          intro p hout hgp
          dsimp [diff]
          rw [hout]
          have hle := ihc p.2.1 p.1.2 p.2.2 hgp
          have hnn := rat_abs_nonneg (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.2.1) p.1.2).map Prod.fst) -
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst))
          grind
        have hbd := C.step_good q₁ s₁ s₂ hgood diff hdiff_nn hdiff_le1 hdiff_zero
        rw [hstep0] at hbd
        grind
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← Dist.expect_sub]
        have h1 := Dist.abs_expect_le (RandSpec.toDist r) (fun x =>
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst))
        have h2 : (RandSpec.toDist r).expect (fun x =>
            (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
             Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst)).abs) ≤
            (RandSpec.toDist r).expect (fun _ => (0 : Rat)) :=
          Dist.expect_mono _ _ _ (fun x => ihc x s₁ s₂ hgood)
        rw [Dist.expect_const] at h2
        grind
      | op p => exact ihc (evalOp p) s₁ s₂ hgood
  intro OpI Op evalOp D _
  unfold unsignedAdvantage signedAdvantage
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    Dist.map_bind, Dist.probBool_bind]
  rw [← C.init_fst, ← C.init_snd, Dist.expect_map, Dist.expect_map, ← Dist.expect_sub]
  have htri := Dist.abs_expect_le C.init (fun p =>
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst))
  have hpoint : ∀ p : o₁.stateType × o₂.stateType,
      (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
       Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)).abs ≤
      (if !C.good p.1 p.2 then (1 : Rat) else 0) := by
    intro p
    cases hg : C.good p.1 p.2
    · simp only [Bool.not_false, ↓reduceIte]
      have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst)
      have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst)
      have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)
      have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)
      rw [rat_abs_le_iff]; grind
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact hcore evalOp D p.1 p.2 hg
  have hexp := Dist.expect_mono C.init _ _ hpoint
  have hinit := C.init_good
  unfold Dist.probEvent at hinit
  grind

/-! ### Step-Indexed Statistical Coupling (Tight Birthday Bounds) -/

/-- Sum `e k + e (k + 1) + ... + e (k + m - 1)` of step-indexed per-query errors. -/
def sumStepErrFrom (e : Nat → Rat) (k : Nat) : Nat → Rat
  | 0     => 0
  | m + 1 => e k + sumStepErrFrom e (k + 1) m

/-- Total step-indexed error `e 0 + e 1 + ... + e (q - 1)` across `q` queries. -/
def sumStepErr (e : Nat → Rat) (q : Nat) : Rat :=
  sumStepErrFrom e 0 q

theorem sumStepErrFrom_nonneg (e : Nat → Rat) (he : ∀ k, 0 ≤ e k) (k m : Nat) :
    0 ≤ sumStepErrFrom e k m := by
  induction m generalizing k with
  | zero => exact Rat.le_refl
  | succ m ih =>
    dsimp only [sumStepErrFrom]
    have h1 := he k
    have h2 := ih (k + 1)
    grind

theorem sumStepErrFrom_succ_right (e : Nat → Rat) (k m : Nat) :
    sumStepErrFrom e k (m + 1) = sumStepErrFrom e k m + e (k + m) := by
  induction m generalizing k with
  | zero => simp only [sumStepErrFrom, Nat.add_zero]; grind
  | succ m ih =>
    change e k + sumStepErrFrom e (k + 1) (m + 1) = e k + sumStepErrFrom e (k + 1) m + e (k + (m + 1))
    rw [ih (k + 1)]
    have h : k + 1 + m = k + (m + 1) := by omega
    rw [h]
    grind

/-- Exact birthday sum identity: `∑_{k=0}^{q-1} (k * c) = (q * (q - 1) / 2) * c`. -/
theorem sumStepErr_linear (c : Rat) (q : Nat) :
    sumStepErr (fun k => (k : Rat) * c) q = (((q * (q - 1)) / 2 : Nat) : Rat) * c := by
  unfold sumStepErr
  induction q with
  | zero => simp [sumStepErrFrom]
  | succ m ih =>
    rw [sumStepErrFrom_succ_right, ih]
    simp only [Nat.zero_add, Nat.add_sub_cancel]
    have hnat : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
      cases m with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hmul : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by grind
        rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
    rw [hnat]
    have hcast : (((m * (m - 1) / 2 + m : Nat) : Rat)) = ((m * (m - 1) / 2 : Nat) : Rat) + (m : Rat) := by grind
    rw [hcast]
    grind

/-- A step-indexed statistical coupling between `o₁` and `o₂` where both the invariant `good k`
and the per-query error `step_err k` depend on the elapsed query count `k = 0, 1, ..., q - 1`.
Yields tight birthday bounds `init_err + ∑_{k=0}^{q-1} step_err k` (e.g., `q(q-1)/(2·2^n)`). -/
structure IndexedStatisticalCoupling {I : Type} {O : OracleSpec I}
    (o₁ o₂ : OracleImpl O) where
  /-- Step-indexed invariant relating coupled states after `k` queries. -/
  good   : Nat → o₁.stateType → o₂.stateType → Bool
  /-- Joint initial distribution over `(o₁.stateType × o₂.stateType)`. -/
  init   : Dist (o₁.stateType × o₂.stateType)
  /-- First marginal of `init` equals `o₁.initialState`. -/
  init_fst : init.map Prod.fst = o₁.initialState
  /-- Second marginal of `init` equals `o₂.initialState`. -/
  init_snd : init.map Prod.snd = o₂.initialState
  /-- Upper bound on the probability that `good 0` fails at initialization. -/
  init_err : Rat
  /-- Proof that `good 0` fails at initialization with probability at most `init_err`. -/
  init_good : Dist.probEvent init (fun p => !good 0 p.1 p.2) ≤ init_err
  /-- Joint per-query transition coupling `o₁.queries q s₁` and `o₂.queries q s₂`. -/
  step   : (q : I) → o₁.stateType → o₂.stateType →
           Dist ((O q × o₁.stateType) × (O q × o₂.stateType))
  /-- First marginal of `step` equals `o₁.queries q s₁`. -/
  step_fst : ∀ q s₁ s₂, (step q s₁ s₂).map Prod.fst = o₁.queries q s₁
  /-- Second marginal of `step` equals `o₂.queries q s₂`. -/
  step_snd : ∀ q s₁ s₂, (step q s₁ s₂).map Prod.snd = o₂.queries q s₂
  /-- Per-query statistical divergence upper bound on query index `k` (`0`-based). -/
  step_err : Nat → Rat
  /-- Non-negativity of `step_err k` for all `k`. -/
  step_err_nonneg : ∀ k, 0 ≤ step_err k
  /-- From any `good k` state pair, any `[0, 1]`-valued test vanishing when outputs agree and
  `good (k + 1)` holds has expectation at most `step_err k`. -/
  step_good : ∀ k q s₁ s₂, good k s₁ s₂ = true →
    ∀ (f : (O q × o₁.stateType) × (O q × o₂.stateType) → Rat),
      (∀ p, 0 ≤ f p) →
      (∀ p, f p ≤ 1) →
      (∀ p, p.1.1 = p.2.1 → good (k + 1) p.1.2 p.2.2 = true → f p = 0) →
      (step q s₁ s₂).expect f ≤ step_err k

/-- Core induction for `IndexedStatisticalCoupling`: starting from elapsed query count `k`
with `good k s₁ s₂ = true`, any `m`-query distinguisher has advantage at most `sumStepErrFrom step_err k m`. -/
theorem indexedStatisticalCoupling_core {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (C : IndexedStatisticalCoupling o₁ o₂)
    (k m : Nat) (D : AdversaryComp Op O Bool) (hD : AdversaryQueryLe (.ofNat m) D)
    (s₁ : o₁.stateType) (s₂ : o₂.stateType) (hgood : C.good k s₁ s₂ = true) :
    (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D s₁).map Prod.fst) -
     Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D s₂).map Prod.fst)).abs ≤
    sumStepErrFrom C.step_err k m := by
  induction m generalizing k D s₁ s₂ with
  | zero =>
    induction D with
    | pure b =>
      simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.probBool_pure, Rat.abs,
        sumStepErrFrom]
      grind
    | call i cont ihc =>
      cases i with
      | oracle q₁ => exact False.elim (Comp.QueryLe.no_call_zero rfl hD)
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← Dist.expect_sub]
        have h1 := Dist.abs_expect_le (RandSpec.toDist r) (fun x =>
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst))
        have h2 : (RandSpec.toDist r).expect (fun x =>
            (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
             Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst)).abs) ≤
            (RandSpec.toDist r).expect (fun _ => sumStepErrFrom C.step_err k 0) :=
          Dist.expect_mono _ _ _ (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hD x))
        rw [Dist.expect_const] at h2
        grind
      | op p => exact ihc (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))
  | succ m ihm =>
    induction D with
    | pure b =>
      simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.probBool_pure, Rat.abs]
      have hnn := sumStepErrFrom_nonneg C.step_err C.step_err_nonneg k (m + 1)
      grind
    | call i cont ihc =>
      cases i with
      | oracle q₁ =>
        have hsub := Comp.QueryLe.inv_call_true rfl hD
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← C.step_fst q₁ s₁ s₂, ← C.step_snd q₁ s₁ s₂, Dist.expect_map, Dist.expect_map,
            ← Dist.expect_sub]
        let diff : (O q₁ × o₁.stateType) × (O q₁ × o₂.stateType) → Rat := fun p =>
          (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst) -
           Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)).abs
        have htri : (Dist.expect (C.step q₁ s₁ s₂) fun p =>
              Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst) -
              Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)).abs ≤
            (C.step q₁ s₁ s₂).expect diff := Dist.abs_expect_le _ _
        let tail : Rat := sumStepErrFrom C.step_err (k + 1) m
        let excess : (O q₁ × o₁.stateType) × (O q₁ × o₂.stateType) → Rat := fun p =>
          if diff p ≤ tail then 0 else diff p
        have hex_nn : ∀ p, 0 ≤ excess p := fun p => by
          dsimp [excess]; split
          · grind
          · exact rat_abs_nonneg _
        have hex_le1 : ∀ p, excess p ≤ 1 := fun p => by
          dsimp [excess]; split
          · grind
          · dsimp [diff]
            have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst)
            have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont p.1.1) p.1.2).map Prod.fst)
            have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)
            have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont p.2.1) p.2.2).map Prod.fst)
            rw [rat_abs_le_iff]; grind
        have hex_zero : ∀ p, p.1.1 = p.2.1 → C.good (k + 1) p.1.2 p.2.2 = true → excess p = 0 := by
          intro p hout hgp
          dsimp [excess]
          have hbound : diff p ≤ tail := by
            dsimp [diff, tail]
            rw [hout]
            exact ihm (k + 1) (cont p.2.1) (hsub p.2.1) p.1.2 p.2.2 hgp
          simp only [hbound, ↓reduceIte]
        have hdiff_le : ∀ p, diff p ≤ excess p + tail := by
          intro p
          dsimp [excess]
          split
          · next hle => grind
          · next hnle =>
            have hnn := sumStepErrFrom_nonneg C.step_err C.step_err_nonneg (k + 1) m
            grind
        have hExpLe : (C.step q₁ s₁ s₂).expect diff ≤ (C.step q₁ s₁ s₂).expect excess + tail := by
          have h1 := Dist.expect_mono (C.step q₁ s₁ s₂) diff (fun p => excess p + tail) hdiff_le
          rw [Dist.expect_add, Dist.expect_const] at h1
          exact h1
        have hExBound : (C.step q₁ s₁ s₂).expect excess ≤ C.step_err k :=
          C.step_good k q₁ s₁ s₂ hgood excess hex_nn hex_le1 hex_zero
        dsimp only [sumStepErrFrom, tail] at hExpLe ⊢
        grind
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.probBool_bind]
        rw [← Dist.expect_sub]
        have h1 := Dist.abs_expect_le (RandSpec.toDist r) (fun x =>
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
            Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst))
        have h2 : (RandSpec.toDist r).expect (fun x =>
            (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (cont x) s₁).map Prod.fst) -
             Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (cont x) s₂).map Prod.fst)).abs) ≤
            (RandSpec.toDist r).expect (fun _ => sumStepErrFrom C.step_err k (m + 1)) :=
          Dist.expect_mono _ _ _ (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hD x))
        rw [Dist.expect_const] at h2
        grind
      | op p => exact ihc (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))

/-- An `IndexedStatisticalCoupling` proves `ObsClose o₁ o₂ (.ofNat q) (C.init_err + sumStepErr C.step_err q)`. -/
theorem obsClose_of_indexedStatisticalCoupling {I : Type} {O : OracleSpec I}
    {o₁ o₂ : OracleImpl O} (C : IndexedStatisticalCoupling o₁ o₂) (q : Nat) :
    ObsClose o₁ o₂ (.ofNat q) (C.init_err + sumStepErr C.step_err q) := by
  intro OpI Op evalOp D hD
  unfold unsignedAdvantage signedAdvantage
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    Dist.map_bind, Dist.probBool_bind]
  rw [← C.init_fst, ← C.init_snd, Dist.expect_map, Dist.expect_map, ← Dist.expect_sub]
  have htri := Dist.abs_expect_le C.init (fun p =>
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst))
  have hpoint : ∀ p : o₁.stateType × o₂.stateType,
      (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
       Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)).abs ≤
      (if !C.good 0 p.1 p.2 then (1 : Rat) else 0) + sumStepErr C.step_err q := by
    intro p
    cases hg : C.good 0 p.1 p.2
    · simp only [Bool.not_false, ↓reduceIte]
      have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst)
      have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst)
      have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)
      have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)
      have hnn := sumStepErrFrom_nonneg C.step_err C.step_err_nonneg 0 q
      have habs : (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D p.1).map Prod.fst) -
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D p.2).map Prod.fst)).abs ≤ 1 := by
        rw [rat_abs_le_iff]; grind
      unfold sumStepErr
      grind
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hcore := indexedStatisticalCoupling_core evalOp C 0 q D hD p.1 p.2 hg
      unfold sumStepErr
      grind
  have hexp := Dist.expect_mono C.init _ _ hpoint
  rw [Dist.expect_add, Dist.expect_const] at hexp
  have hinit := C.init_good
  unfold Dist.probEvent at hinit
  grind

end ConstructiveReductions
