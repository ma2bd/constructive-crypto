import ConstructiveCrypto.Comp.RedFamily

/-!
# Security Games & Adversarial Advantage (`IndGame`, `WinGame`)

Unifies two-oracle indistinguishability games (`IndGame`) and single-oracle search/winning
games (`WinGame`, covering fixed-function collision resistance, factoring, and EUF-CMA),
together with exact rational advantage definitions and combiner linearity theorems.
-/

namespace ConstructiveCrypto

/-- Two-oracle indistinguishability game over interface `O`. -/
structure IndGame {I : Type} (O : OracleSpec I) : Type 1 where
  /-- Left (typically real) oracle implementation. -/
  left  : OracleImpl O
  /-- Right (typically ideal) oracle implementation. -/
  right : OracleImpl O

/-- Single-oracle winning/search game over interface `O` with adversary output type `Out`
and decidable winning predicate `win : Out → impl.stateType → Bool`. -/
structure WinGame {I : Type} (O : OracleSpec I) (Out : Type) : Type 1 where
  /-- Underlying stateful probabilistic oracle implementation. -/
  impl : OracleImpl O
  /-- Decidable winning predicate evaluated on `(adversaryOutput, finalOracleState)`. -/
  win  : Out → impl.stateType → Bool

/-- Signed distinguishing advantage of `D` between oracles `o₁` and `o₂`:
`Pr[D^{o₁} = true] - Pr[D^{o₂} = true] ∈ [-1, 1]`. -/
def advSigned {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ : OracleImpl O) : Rat :=
  Dist.probBool (AdvComp.run evalOp D o₁) - Dist.probBool (AdvComp.run evalOp D o₂)

/-- Unsigned distinguishing advantage `|advSigned| ∈ [0, 1]`. -/
def advUnsigned {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ : OracleImpl O) : Rat :=
  (advSigned evalOp D o₁ o₂).abs

/-- Winning probability of adversary `A` in winning game `W`: `Pr[(out, s) ← runWithState A W.impl; W.win out s]`. -/
def advWin {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (A : AdvComp Op O Out) (W : WinGame O Out) : Rat :=
  Dist.probEvent (AdvComp.runWithState evalOp A W.impl) (fun p => W.win p.1 p.2)

@[simp] theorem advSigned_refl {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o : OracleImpl O) :
    advSigned evalOp D o o = 0 := by
  unfold advSigned; grind

theorem advSigned_symm {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    advSigned evalOp D o₁ o₂ = -advSigned evalOp D o₂ o₁ := by
  unfold advSigned; grind

theorem advSigned_trans {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ o₃ : OracleImpl O) :
    advSigned evalOp D o₁ o₃ = advSigned evalOp D o₁ o₂ + advSigned evalOp D o₂ o₃ := by
  unfold advSigned; grind

theorem advUnsigned_nonneg {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    0 ≤ advUnsigned evalOp D o₁ o₂ :=
  rat_abs_nonneg _

theorem advWin_nonneg {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (A : AdvComp Op O Out) (W : WinGame O Out) :
    0 ≤ advWin evalOp A W :=
  Dist.probEvent_nonneg _ _

theorem advWin_le_one {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (A : AdvComp Op O Out) (W : WinGame O Out) :
    advWin evalOp A W ≤ 1 :=
  Dist.probEvent_le_one _ _

/-- Flipping a distinguisher's output bit negates its signed advantage. -/
theorem advSigned_map_not {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    advSigned evalOp (D.map Bool.not) o₁ o₂ = -advSigned evalOp D o₁ o₂ := by
  have hrun : ∀ o : OracleImpl O,
      AdvComp.run evalOp (D.map Bool.not) o = (AdvComp.run evalOp D o).map Bool.not := by
    intro o
    simp only [AdvComp.run, AdvComp.runWithState, ← OracleReduction.evalAdvState_eq_simulate,
      Comp.map, OracleReduction.evalAdvState_bind, OracleReduction.evalAdvState,
      Dist.map_bind, Dist.map_map]
    rfl
  unfold advSigned
  rw [hrun o₁, hrun o₂, Dist.probBool_not, Dist.probBool_not]
  grind

/-- Reduction invariance of signed advantage: `adv(D, r ◇ o₁, r ◇ o₂) = adv(r(D), o₁, o₂)`. -/
theorem advSigned_reduction {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (D : AdvComp Op O₂ Bool)
    (r : OracleReduction Op O₁ O₂) (o₁ o₂ : OracleImpl O₁) :
    advSigned evalOp D (r.apply evalOp o₁) (r.apply evalOp o₂) =
    advSigned evalOp (r.applyToAdv D) o₁ o₂ := by
  unfold advSigned
  rw [OracleReduction.goodDoubleAction, OracleReduction.goodDoubleAction]

/-- Oriented reduction flips signed advantage iff `r.flip = true`. -/
theorem advSigned_oriented_negate {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (D : AdvComp Op O₂ Bool)
    (r : OrientedReduction Op O₁ O₂) (o₁ o₂ : OracleImpl O₁) :
    advSigned evalOp (r.negate.applyToAdv D) o₁ o₂ =
    -advSigned evalOp (r.applyToAdv D) o₁ o₂ := by
  unfold OrientedReduction.applyToAdv OrientedReduction.negate
  cases hf : r.flip
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    have h1 : (r.red.applyToAdv D).map (fun b => b) = r.red.applyToAdv D := Comp.bind_pure _
    rw [h1]
    exact advSigned_map_not evalOp (r.red.applyToAdv D) o₁ o₂
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (r.red.applyToAdv D).map (fun b => b) = r.red.applyToAdv D := Comp.bind_pure _
    rw [h1, advSigned_map_not]
    grind

/-- Exact linearity of `RedFamily.combine`: weight times combined advantage equals the sum
of advantages across all branches `idx : Fin rf.weight`. -/
theorem advSigned_redFamily_combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : RedFamily Op O₁ O₂) (hw : 0 < rf.weight)
    (D : AdvComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    (rf.weight : Rat) * advSigned evalOp ((rf.combine hw).applyToAdv D) o₁ o₂ =
    sumRat ((List.finRange rf.weight).map fun idx =>
      advSigned evalOp ((rf.select idx).applyToAdv D) o₁ o₂) := by
  unfold advSigned
  rw [RedFamily.combine_run_eq, RedFamily.combine_run_eq, Dist.probBool_bind, Dist.probBool_bind,
      Dist.expect_uniformFin, Dist.expect_uniformFin]
  have hsub : sumRat ((List.finRange rf.weight).map fun idx =>
        Dist.probBool (AdvComp.run evalOp ((rf.select idx).applyToAdv D) o₁)) / (rf.weight : Rat) -
      sumRat ((List.finRange rf.weight).map fun idx =>
        Dist.probBool (AdvComp.run evalOp ((rf.select idx).applyToAdv D) o₂)) / (rf.weight : Rat) =
      sumRat ((List.finRange rf.weight).map fun idx =>
        Dist.probBool (AdvComp.run evalOp ((rf.select idx).applyToAdv D) o₁) -
        Dist.probBool (AdvComp.run evalOp ((rf.select idx).applyToAdv D) o₂)) / (rf.weight : Rat) := by
    rw [sumRat_map_sub, Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  rw [hsub]
  exact rat_mul_div_cancel (rat_natCast_ne_zero hw)

/-- Exact linearity of `WinRedFamily.combine`: weight times combined winning probability equals
the sum of winning probabilities across all branches `idx : Fin wf.weight`. -/
theorem advWin_winRedFamily_combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinRedFamily Op O₁ O₂ Out₁ Out₂) (hw : 0 < wf.weight)
    (A : AdvComp Op O₂ Out₂) (W : WinGame O₁ Out₁) :
    (wf.weight : Rat) * advWin evalOp ((wf.combine hw).applyToAdv A) W =
    sumRat ((List.finRange wf.weight).map fun idx =>
      advWin evalOp ((wf.select idx).applyToAdv A) W) := by
  unfold advWin Dist.probEvent
  rw [WinRedFamily.combine_runWithState_eq, Dist.expect_bind, Dist.expect_uniformFin]
  exact rat_mul_div_cancel (rat_natCast_ne_zero hw)

/-- Helper: total weighted advantage of a `RedFamily` (0 when `weight = 0`, otherwise `weight * advSigned`). -/
def redFamilyWeightedAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : RedFamily Op O₁ O₂) (D : AdvComp Op O₂ Bool)
    (o₁ o₂ : OracleImpl O₁) : Rat :=
  if hw : 0 < rf.weight then
    (rf.weight : Rat) * advSigned evalOp ((rf.combine hw).applyToAdv D) o₁ o₂
  else 0

theorem redFamilyWeightedAdv_eq_sum {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : RedFamily Op O₁ O₂) (D : AdvComp Op O₂ Bool)
    (o₁ o₂ : OracleImpl O₁) :
    redFamilyWeightedAdv evalOp rf D o₁ o₂ =
    sumRat ((List.finRange rf.weight).map fun idx =>
      advSigned evalOp ((rf.select idx).applyToAdv D) o₁ o₂) := by
  unfold redFamilyWeightedAdv
  split
  · next hw => exact advSigned_redFamily_combine evalOp rf hw D o₁ o₂
  · next hnw =>
    have hnil : List.finRange rf.weight = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
    rw [hnil]; rfl

/-- Helper: total weighted winning probability of a `WinRedFamily`. -/
def winRedFamilyWeightedAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinRedFamily Op O₁ O₂ Out₁ Out₂) (A : AdvComp Op O₂ Out₂)
    (W : WinGame O₁ Out₁) : Rat :=
  if hw : 0 < wf.weight then
    (wf.weight : Rat) * advWin evalOp ((wf.combine hw).applyToAdv A) W
  else 0

theorem winRedFamilyWeightedAdv_eq_sum {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinRedFamily Op O₁ O₂ Out₁ Out₂) (A : AdvComp Op O₂ Out₂)
    (W : WinGame O₁ Out₁) :
    winRedFamilyWeightedAdv evalOp wf A W =
    sumRat ((List.finRange wf.weight).map fun idx =>
      advWin evalOp ((wf.select idx).applyToAdv A) W) := by
  unfold winRedFamilyWeightedAdv
  split
  · next hw => exact advWin_winRedFamily_combine evalOp wf hw A W
  · next hnw =>
    have hnil : List.finRange wf.weight = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
    rw [hnil]; rfl

theorem winRedFamilyWeightedAdv_nonneg {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinRedFamily Op O₁ O₂ Out₁ Out₂) (A : AdvComp Op O₂ Out₂)
    (W : WinGame O₁ Out₁) :
    0 ≤ winRedFamilyWeightedAdv evalOp wf A W := by
  unfold winRedFamilyWeightedAdv
  split
  · exact Rat.mul_nonneg (rat_natCast_nonneg _) (advWin_nonneg _ _ _)
  · grind

end ConstructiveCrypto
