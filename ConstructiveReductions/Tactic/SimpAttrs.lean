import ConstructiveReductions.Tactic.SimpAttrDefs
import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Calculus.Soundness
import ConstructiveReductions.Semantics.Counting

/-!
# Simp Set Lemmas & Core Evaluation Helpers (`Tactic.SimpAttrs`)

Populates the `simp_dist`, `simp_red`, `simp_sound`, and `simp_rf` simp sets and provides
reusable semantic evaluation and soundness-reduction lemmas shared across the Tactics Layer and
all examples.
-/

namespace ConstructiveReductions

/-! ### Core `evalAdversaryState` & `evalReduction` Evaluation Lemmas -/

@[simp, simp_red] theorem evalAdversaryState_pure {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So α : Type} (qo : (q : I) → RandState So (O q)) (a : α) (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (Comp.pure a) so = Dist.pure (a, so) := rfl

@[simp, simp_red] theorem evalAdversaryState_sample {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RandState So (O q))
    (α : Type) [s : ComputableSample α] (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (AdversaryComp.sample (Op := Op) (O := O) α) so =
    (ComputableSample.uniformDist α).map (fun a => (a, so)) := by
  simp only [AdversaryComp.sample, OracleReduction.evalAdversaryState, RandSpec.toDist,
    ComputableSample.uniformDist, Dist.map_map]
  rfl

@[simp, simp_red] theorem evalAdversaryState_query {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RandState So (O q))
    (q : I) (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (AdversaryComp.query (Op := Op) (O := O) q) so = qo q so := by
  simp only [AdversaryComp.query, Comp.query, OracleReduction.evalAdversaryState]
  exact Dist.bind_pure (qo q so)

@[simp_red] theorem evalAdversaryState_op {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RandState So (O q))
    (p : OpI) (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (AdversaryComp.op (Op := Op) (O := O) p) so =
    Dist.pure (evalOp p, so) := rfl

@[simp, simp_red] theorem evalReduction_pure {OpI I Sr So α : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q)) (a : α) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (Comp.pure a) st = Dist.pure (a, st) := rfl

@[simp, simp_red] theorem evalReduction_sample {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q))
    (α : Type) [s : ComputableSample α] (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.sample (Op := Op) (O := O) (S := Sr) α) st =
    (ComputableSample.uniformDist α).map (fun a => (a, st)) := by
  simp only [ReductionComp.sample, OracleReduction.evalReduction, RandSpec.toDist,
    ComputableSample.uniformDist, Dist.map_map]
  rfl

@[simp, simp_red] theorem evalReduction_query {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q))
    (q : I) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.query (Op := Op) (O := O) (S := Sr) q) st =
    (qo q st.2).map (fun p => (p.1, (st.1, p.2))) := rfl

@[simp_red] theorem evalReduction_op {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q))
    (p : OpI) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.op (Op := Op) (O := O) (S := Sr) p) st =
    Dist.pure (evalOp p, st) := rfl

@[simp, simp_red] theorem evalReduction_get {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q)) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.get (Op := Op) (O := O) (S := Sr)) st =
    Dist.pure (st.1, st) := rfl

@[simp, simp_red] theorem evalReduction_set {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q)) (sr' : Sr) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.set (Op := Op) (O := O) (S := Sr) sr') st =
    Dist.pure ((), (sr', st.2)) := rfl

/-- Evaluating a `Comp.bind` inside `evalReduction`. -/
@[simp_red] theorem evalReduction_bind {OpI I Sr So α β : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q))
    (a : ReductionComp Op O Sr α) (f : α → ReductionComp Op O Sr β) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (a.bind f) st =
    (OracleReduction.evalReduction evalOp qo a st).bind (fun p =>
      OracleReduction.evalReduction evalOp qo (f p.1) p.2) := by
  induction a generalizing st with
  | pure x => rfl
  | call i k ih =>
    cases i with
    | oracle q =>
      simp only [Comp.call_bind, OracleReduction.evalReduction, Dist.bind_assoc]
      apply congrArg (Dist.bind (qo q st.2))
      funext p; exact ih p.1 (st.1, p.2)
    | rand rd =>
      simp only [Comp.call_bind, OracleReduction.evalReduction, Dist.bind_assoc]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x st
    | op p => exact ih (evalOp p) st
    | getState => exact ih st.1 st
    | setState sr' => exact ih () (sr', st.2)

@[simp, simp_red] theorem mapSecond_apply {α S₁ S₂ : Type} (f : S₁ → S₂) (a : α) (s : S₁) :
    mapSecond f (a, s) = (a, f s) := rfl

@[simp, simp_red] theorem bindSecond_apply {α S₁ S₂ : Type} (f : S₁ → Dist S₂) (a : α) (s : S₁) :
    bindSecond f (a, s) = (f s).map (fun s' => (a, s')) := rfl

theorem dist_map_const {α β : Type} (d : Dist α) (b : β) :
    d.map (fun _ => b) = Dist.pure b := Dist.map_const d b

theorem dist_bind_map_comm {α β γ : Type} (d₁ : Dist α) (d₂ : Dist β) (f : α → β → γ) :
    d₁.bind (fun a => d₂.map (fun b => f a b)) =
    d₂.bind (fun b => d₁.map (fun a => f a b)) :=
  Dist.bind_comm d₁ d₂ (fun a b => Dist.pure (f a b))

/-! ### Core Soundness Unfolding Helpers -/

/-- `OracleReduction.identity` preserves signed distinguishing advantage. -/
@[simp_sound] theorem signedAdvantage_identity_applyToAdversary {OpI I : Type}
    {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    signedAdvantage evalOp ((OracleReduction.identity Op O).applyToAdversary D) o₁ o₂ =
    signedAdvantage evalOp D o₁ o₂ := by
  unfold signedAdvantage
  rw [OracleReduction.applyToAdversary_identity_run, OracleReduction.applyToAdversary_identity_run]

/-- `winSum` over `WinAssumptions.empty` is always `0`. -/
@[simp_sound] theorem IndReductionBundle.winSum_empty {OpI IIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : IndReductionBundle Op IndAs WinAssumptions.empty O)
    (D : AdversaryComp Op O Bool) :
    B.winSum evalOp D = 0 := rfl

/-- `identity.compose r` has identical distinguishing advantage to `r`. -/
@[simp_sound] theorem signedAdvantage_identity_compose {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp (((OracleReduction.identity Op O₁).compose r).applyToAdversary D) o₁ o₂ =
    signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  unfold signedAdvantage
  rw [OracleReduction.applyToAdversary_compose, OracleReduction.applyToAdversary_identity_run,
      OracleReduction.applyToAdversary_identity_run]

/-- Absolute value of `reductionFamilyWeightedAdvantage` equals `weight * unsignedAdvantage`
of the combined attack. -/
theorem reductionFamilyWeightedAdvantage_abs_combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : ReductionFamily Op O₁ O₂) (hw : 0 < rf.weight)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    (reductionFamilyWeightedAdvantage evalOp rf D o₁ o₂).abs =
    (rf.weight : Rat) * unsignedAdvantage evalOp ((rf.combine hw).applyToAdversary D) o₁ o₂ := by
  unfold reductionFamilyWeightedAdvantage
  simp only [hw, ↓reduceDIte]
  exact rat_abs_mul_nonneg (rat_natCast_nonneg _) _

/-- Oriented reduction with `flip = false` has the exact same signed advantage as `r.red`. -/
@[simp_sound] theorem signedAdvantage_oriented_false {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp (({ red := r, flip := false } : OrientedReduction Op O₁ O₂).applyToAdversary D) o₁ o₂ =
    signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  unfold OrientedReduction.applyToAdversary
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h : (r.applyToAdversary D).map (fun b => b) = r.applyToAdversary D := Comp.bind_pure _
  rw [h]

/-- Oriented reduction with `flip = true` negates the signed advantage of `r.red`. -/
@[simp_sound] theorem signedAdvantage_oriented_true {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp (({ red := r, flip := true } : OrientedReduction Op O₁ O₂).applyToAdversary D) o₁ o₂ =
    -signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  have h := signedAdvantage_oriented_negate evalOp D ({ red := r, flip := false } : OrientedReduction Op O₁ O₂) o₁ o₂
  rw [signedAdvantage_oriented_false] at h
  exact h

/-- `OrientedReduction.applyToAdversary` with `flip := false` is identically `r.applyToAdversary`. -/
@[simp_sound] theorem orientedReduction_applyToAdversary_false {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (D : AdversaryComp Op O₂ Bool) :
    (OrientedReduction.mk r false).applyToAdversary D = r.applyToAdversary D := by
  unfold OrientedReduction.applyToAdversary
  simp only [Bool.false_eq_true, ↓reduceIte, Comp.map, Comp.bind_pure]

/-- `WinReduction.ofOriented r` has the exact same `applyToAdversary` as `r`. -/
@[simp_sound] theorem winReduction_ofOriented_applyToAdversary {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) (D : AdversaryComp Op O₂ Bool) :
    (WinReduction.ofOriented r).applyToAdversary D = r.applyToAdversary D := by
  unfold WinReduction.ofOriented WinReduction.applyToAdversary OrientedReduction.applyToAdversary
    OracleReduction.applyToAdversary
  simp only [Comp.map, Comp.bind_assoc, Comp.pure_bind]

/-- Exact transitivity of `ObsEq` (`0 + 0 = 0`). -/
theorem obsEq_trans {I : Type} {O : OracleSpec I} {o₁ o₂ o₃ : OracleImpl O}
    (h₁ : ObsEq o₁ o₂) (h₂ : ObsEq o₂ o₃) : ObsEq o₁ o₃ := by
  intro OpI Op evalOp D hD
  have h := ObsClose.trans h₁ h₂ evalOp D hD
  have hz : (0 : Rat) + 0 = 0 := by grind
  rw [hz] at h
  exact h

/-- Promote any `ObsClose o₁ o₂ q_b δ` proof to `IndProof` (automatically proving `0 ≤ δ`
by evaluating on the 0-query distinguisher `Comp.pure false`). -/
@[simp_sound] def IndProof.ofObsClose {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {δ : Rat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (h : ObsClose o₁ o₂ q_b δ) : IndProof evalOp IndAs WinAs q_b o₁ o₂ :=
  .obsClose q_b δ
    (Rat.le_trans (rat_abs_nonneg _) (h (Op := Op) evalOp (Comp.pure false) (Comp.QueryLe.pure false)))
    h

/-- Helper: `-(0 : Rat) = 0` for `simp_sound`. -/
@[simp_sound] theorem rat_neg_zero_sound : -(0 : Rat) = 0 := rfl

/-- Helper: `0 + x = x` in `Rat` for `simp_sound` zero-branch collapsing. -/
@[simp_sound] theorem rat_zero_add_sound (x : Rat) : (0 : Rat) + x = x := by grind

/-- Helper: `x + 0 = x` in `Rat` for `simp_sound` zero-branch collapsing. -/
@[simp_sound] theorem rat_add_zero_sound (x : Rat) : x + (0 : Rat) = x := by grind

/-- Helper: `(0 : Rat).abs = 0` for `simp_sound`. -/
@[simp_sound] theorem rat_abs_zero_sound : (0 : Rat).abs = 0 := rfl

/-- Helper: `(-x).abs = x.abs` for `simp_sound`. -/
@[simp_sound] theorem rat_abs_neg_sound (x : Rat) : (-x).abs = x.abs := rat_abs_neg x

/-- Helper: `1 * x = x` in `Rat` for `simp_sound`. -/
@[simp_sound] theorem rat_one_mul_sound (x : Rat) : (1 : Rat) * x = x := by grind

/-- Helper: `0 * x = 0` in `Rat` for `simp_sound`. -/
@[simp_sound] theorem rat_zero_mul_sound (x : Rat) : (0 : Rat) * x = 0 := by grind

/-- Helper: `|signedAdvantage| = unsignedAdvantage` for `simp_sound`. -/
@[simp_sound] theorem signedAdvantage_abs_eq_unsigned {OpI I : Type} {Op : OracleSpec OpI}
    {O : OracleSpec I} (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    (signedAdvantage evalOp D o₁ o₂).abs = unsignedAdvantage evalOp D o₁ o₂ := rfl

/-! ### Populate `simp_dist`, `simp_red`, `simp_sound`, and `simp_rf` Attributes -/

attribute [simp_dist]
  Dist.pure_bind Dist.bind_pure Dist.bind_assoc
  Dist.map_pure Dist.map_bind Dist.bind_map Dist.map_map Dist.map_id Dist.map_const
  Dist.expect_pure Dist.expect_bind Dist.expect_map Dist.expect_const Dist.expect_add
  Dist.expect_const_mul
  Dist.uniformBitVec_xor_left Dist.uniformBitVec_xor_right
  Dist.uniformBitVec_eq_prob Dist.uniformFin_eq_prob
  ComputableSample.uniformDist_bitVec ComputableSample.uniformDist_eq_prob
  ComputableSample.uniformDist_pointProb

attribute [simp_red]
  OracleReduction.apply OracleReduction.evalAdversaryState_bind
  Comp.pure_bind Comp.bind_pure Comp.bind_assoc Comp.call_bind Comp.map

attribute [simp_sound]
  IndReductionBundle.indUnsignedSum IndReductionBundle.winSum
  IndReductionBundle.append IndReductionBundle.pureLoss
  IndReductionBundle.precompose IndReductionBundle.flip
  compileInd compileWin
  IndAssumptions.single IndAssumptions.oplus IndAssumptions.left IndAssumptions.right
  WinAssumptions.empty WinAssumptions.single
  IndProof.ofObsEq IndProof.ofObsEqBounded
  List.map_cons List.map_nil List.cons_append List.nil_append
  sumRat_cons sumRat_nil
  reductionFamilyWeightedAdvantage_append reductionFamilyWeightedAdvantage_empty
  reductionFamilyWeightedAdvantage_precompose reductionFamilyWeightedAdvantage_flip
  reductionFamilyWeightedAdvantage_single
  OrientedReduction.identity

attribute [simp_rf]
  hasDup_nil hasDup_cons

end ConstructiveReductions
