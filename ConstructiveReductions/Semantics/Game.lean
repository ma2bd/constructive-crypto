import ConstructiveReductions.Comp.ReductionFamily

/-!
# Security Games & Adversarial Advantage (`IndGame`, `WinGame`)

Unifies two-oracle indistinguishability games (`IndGame`) and single-oracle search/winning
games (`WinGame`, covering fixed-function collision resistance, factoring, and EUF-CMA),
together with exact rational advantage definitions and combiner linearity theorems.
-/

namespace ConstructiveReductions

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
def signedAdvantage {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) : Rat :=
  Dist.probBool (AdversaryComp.run evalOp D o₁) - Dist.probBool (AdversaryComp.run evalOp D o₂)

/-- Unsigned distinguishing advantage `|signedAdvantage| ∈ [0, 1]`. -/
def unsignedAdvantage {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) : Rat :=
  (signedAdvantage evalOp D o₁ o₂).abs

/-- Winning probability of adversary `A` in winning game `W`: `Pr[(out, s) ← runWithState A W.impl; W.win out s]`. -/
def winProbability {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (A : AdversaryComp Op O Out) (W : WinGame O Out) : Rat :=
  Dist.probEvent (AdversaryComp.runWithState evalOp A W.impl) (fun p => W.win p.1 p.2)

@[simp] theorem advSigned_refl {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o : OracleImpl O) :
    signedAdvantage evalOp D o o = 0 := by
  unfold signedAdvantage; grind

theorem signedAdvantage_symm {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    signedAdvantage evalOp D o₁ o₂ = -signedAdvantage evalOp D o₂ o₁ := by
  unfold signedAdvantage; grind

theorem signedAdvantage_trans {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ o₃ : OracleImpl O) :
    signedAdvantage evalOp D o₁ o₃ = signedAdvantage evalOp D o₁ o₂ + signedAdvantage evalOp D o₂ o₃ := by
  unfold signedAdvantage; grind

theorem unsignedAdvantage_nonneg {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    0 ≤ unsignedAdvantage evalOp D o₁ o₂ :=
  rat_abs_nonneg _

theorem winProbability_nonneg {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (A : AdversaryComp Op O Out) (W : WinGame O Out) :
    0 ≤ winProbability evalOp A W :=
  Dist.probEvent_nonneg _ _

theorem winProbability_le_one {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (A : AdversaryComp Op O Out) (W : WinGame O Out) :
    winProbability evalOp A W ≤ 1 :=
  Dist.probEvent_le_one _ _

/-- Flipping a distinguisher's output bit negates its signed advantage. -/
theorem signedAdvantage_map_not {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    signedAdvantage evalOp (D.map Bool.not) o₁ o₂ = -signedAdvantage evalOp D o₁ o₂ := by
  have hrun : ∀ o : OracleImpl O,
      AdversaryComp.run evalOp (D.map Bool.not) o = (AdversaryComp.run evalOp D o).map Bool.not := by
    intro o
    simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
      Comp.map, OracleReduction.evalAdversaryState_bind, OracleReduction.evalAdversaryState,
      Dist.map_bind, Dist.map_map]
    rfl
  unfold signedAdvantage
  rw [hrun o₁, hrun o₂, Dist.probBool_not, Dist.probBool_not]
  grind

/-- Reduction invariance of signed advantage: `adv(D, r ◇ o₁, r ◇ o₂) = adv(r(D), o₁, o₂)`. -/
theorem signedAdvantage_reduction {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (D : AdversaryComp Op O₂ Bool)
    (r : OracleReduction Op O₁ O₂) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp D (r.apply evalOp o₁) (r.apply evalOp o₂) =
    signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  unfold signedAdvantage
  rw [OracleReduction.goodDoubleAction, OracleReduction.goodDoubleAction]

/-- Oriented reduction flips signed advantage iff `r.flip = true`. -/
theorem signedAdvantage_oriented_negate {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (D : AdversaryComp Op O₂ Bool)
    (r : OrientedReduction Op O₁ O₂) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp (r.negate.applyToAdversary D) o₁ o₂ =
    -signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  unfold OrientedReduction.applyToAdversary OrientedReduction.negate
  cases hf : r.flip
  · simp only [Bool.not_false, ↓reduceIte, Bool.false_eq_true]
    have h1 : (r.red.applyToAdversary D).map (fun b => b) = r.red.applyToAdversary D := Comp.bind_pure _
    rw [h1]
    exact signedAdvantage_map_not evalOp (r.red.applyToAdversary D) o₁ o₂
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have h1 : (r.red.applyToAdversary D).map (fun b => b) = r.red.applyToAdversary D := Comp.bind_pure _
    rw [h1, signedAdvantage_map_not]
    grind

/-- Exact linearity of `ReductionFamily.combine`: weight times combined advantage equals the sum
of advantages across all branches `idx : Fin rf.weight`. -/
theorem signedAdvantage_reductionFamily_combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : ReductionFamily Op O₁ O₂) (hw : 0 < rf.weight)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    (rf.weight : Rat) * signedAdvantage evalOp ((rf.combine hw).applyToAdversary D) o₁ o₂ =
    sumRat ((List.finRange rf.weight).map fun idx =>
      signedAdvantage evalOp ((rf.select idx).applyToAdversary D) o₁ o₂) := by
  unfold signedAdvantage
  rw [ReductionFamily.combine_run_eq, ReductionFamily.combine_run_eq, Dist.probBool_bind, Dist.probBool_bind,
      Dist.expect_uniformFin, Dist.expect_uniformFin]
  have hsub : sumRat ((List.finRange rf.weight).map fun idx =>
        Dist.probBool (AdversaryComp.run evalOp ((rf.select idx).applyToAdversary D) o₁)) / (rf.weight : Rat) -
      sumRat ((List.finRange rf.weight).map fun idx =>
        Dist.probBool (AdversaryComp.run evalOp ((rf.select idx).applyToAdversary D) o₂)) / (rf.weight : Rat) =
      sumRat ((List.finRange rf.weight).map fun idx =>
        Dist.probBool (AdversaryComp.run evalOp ((rf.select idx).applyToAdversary D) o₁) -
        Dist.probBool (AdversaryComp.run evalOp ((rf.select idx).applyToAdversary D) o₂)) / (rf.weight : Rat) := by
    rw [sumRat_map_sub, Rat.div_def, Rat.div_def, Rat.div_def]
    grind
  rw [hsub]
  exact rat_mul_div_cancel (rat_natCast_ne_zero hw)

/-- Exact linearity of `WinReductionFamily.combine`: weight times combined winning probability equals
the sum of winning probabilities across all branches `idx : Fin wf.weight`. -/
theorem winProbability_winReductionFamily_combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (hw : 0 < wf.weight)
    (A : AdversaryComp Op O₂ Out₂) (W : WinGame O₁ Out₁) :
    (wf.weight : Rat) * winProbability evalOp ((wf.combine hw).applyToAdversary A) W =
    sumRat ((List.finRange wf.weight).map fun idx =>
      winProbability evalOp ((wf.select idx).applyToAdversary A) W) := by
  unfold winProbability Dist.probEvent
  rw [WinReductionFamily.combine_runWithState_eq, Dist.expect_bind, Dist.expect_uniformFin]
  exact rat_mul_div_cancel (rat_natCast_ne_zero hw)

/-- Helper: total weighted advantage of a `ReductionFamily` (0 when `weight = 0`, otherwise `weight * signedAdvantage`). -/
def reductionFamilyWeightedAdvantage {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : ReductionFamily Op O₁ O₂) (D : AdversaryComp Op O₂ Bool)
    (o₁ o₂ : OracleImpl O₁) : Rat :=
  if hw : 0 < rf.weight then
    (rf.weight : Rat) * signedAdvantage evalOp ((rf.combine hw).applyToAdversary D) o₁ o₂
  else 0

theorem reductionFamilyWeightedAdvantage_eq_sum {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : ReductionFamily Op O₁ O₂) (D : AdversaryComp Op O₂ Bool)
    (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp rf D o₁ o₂ =
    sumRat ((List.finRange rf.weight).map fun idx =>
      signedAdvantage evalOp ((rf.select idx).applyToAdversary D) o₁ o₂) := by
  unfold reductionFamilyWeightedAdvantage
  split
  · next hw => exact signedAdvantage_reductionFamily_combine evalOp rf hw D o₁ o₂
  · next hnw =>
    have hnil : List.finRange rf.weight = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
    rw [hnil]; rfl

/-- Helper: total weighted winning probability of a `WinReductionFamily`. -/
def winReductionFamilyWeightedProbability {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (A : AdversaryComp Op O₂ Out₂)
    (W : WinGame O₁ Out₁) : Rat :=
  if hw : 0 < wf.weight then
    (wf.weight : Rat) * winProbability evalOp ((wf.combine hw).applyToAdversary A) W
  else 0

theorem winReductionFamilyWeightedProbability_eq_sum {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (A : AdversaryComp Op O₂ Out₂)
    (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp wf A W =
    sumRat ((List.finRange wf.weight).map fun idx =>
      winProbability evalOp ((wf.select idx).applyToAdversary A) W) := by
  unfold winReductionFamilyWeightedProbability
  split
  · next hw => exact winProbability_winReductionFamily_combine evalOp wf hw A W
  · next hnw =>
    have hnil : List.finRange wf.weight = [] := by
      rw [List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
    rw [hnil]; rfl

theorem winReductionFamilyWeightedProbability_nonneg {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (A : AdversaryComp Op O₂ Out₂)
    (W : WinGame O₁ Out₁) :
    0 ≤ winReductionFamilyWeightedProbability evalOp wf A W := by
  unfold winReductionFamilyWeightedProbability
  split
  · exact Rat.mul_nonneg (rat_natCast_nonneg _) (winProbability_nonneg _ _ _)
  · grind

end ConstructiveReductions
