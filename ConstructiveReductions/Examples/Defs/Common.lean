import ConstructiveReductions.Tactic.GameHopping

/-!
# Common Oracle-Specification & Evaluation Helpers for Case Studies

Provides semantic evaluation simplification lemmas for `AdversaryComp`/`ReductionComp` builders,
standard 1-oracle (`singleSpec`) and 2-oracle (`pairSpec`) specifications, and `BitVec` splitting
helpers.
-/

namespace ConstructiveReductions

/-- Oracle specification with a single family of queries `Q` returning `R`. -/
abbrev singleSpec (Q R : Type) : OracleSpec Q := fun _ => R

/-- Oracle specification with two query interfaces: left (`Q₁ → R₁`) and right (`Q₂ → R₂`). -/
abbrev pairSpec (Q₁ R₁ Q₂ R₂ : Type) : OracleSpec (Q₁ ⊕ Q₂)
  | .inl _ => R₁
  | .inr _ => R₂

/-! ### Semantic Evaluation Lemmas for Builders -/

@[simp] theorem evalAdversaryState_sample {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RandState So (O q))
    (α : Type) [s : ComputableSample α] (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (AdversaryComp.sample (Op := Op) (O := O) α) so =
    (ComputableSample.uniformDist α).map (fun a => (a, so)) := by
  simp only [AdversaryComp.sample, OracleReduction.evalAdversaryState, RandSpec.toDist,
    ComputableSample.uniformDist, Dist.map_map]
  rfl

@[simp] theorem evalAdversaryState_query {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RandState So (O q))
    (q : I) (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (AdversaryComp.query (Op := Op) (O := O) q) so = qo q so := by
  simp only [AdversaryComp.query, Comp.query, OracleReduction.evalAdversaryState]
  exact Dist.bind_pure (qo q so)

@[simp] theorem evalReduction_sample {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q))
    (α : Type) [s : ComputableSample α] (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.sample (Op := Op) (O := O) (S := Sr) α) st =
    (ComputableSample.uniformDist α).map (fun a => (a, st)) := by
  simp only [ReductionComp.sample, OracleReduction.evalReduction, RandSpec.toDist,
    ComputableSample.uniformDist, Dist.map_map]
  rfl

@[simp] theorem evalReduction_query {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q))
    (q : I) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.query (Op := Op) (O := O) (S := Sr) q) st =
    (qo q st.2).map (fun p => (p.1, (st.1, p.2))) := rfl

@[simp] theorem evalReduction_get {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q)) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.get (Op := Op) (O := O) (S := Sr)) st =
    Dist.pure (st.1, st) := rfl

@[simp] theorem evalReduction_set {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q)) (sr' : Sr) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (ReductionComp.set (Op := Op) (O := O) (S := Sr) sr') st =
    Dist.pure ((), (sr', st.2)) := rfl

/-- Evaluating a `Comp.bind` inside `evalReduction`. -/
theorem evalReduction_bind {OpI I Sr So α β : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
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

@[simp] theorem evalAdversaryState_pure {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So α : Type} (qo : (q : I) → RandState So (O q)) (a : α) (so : So) :
    OracleReduction.evalAdversaryState evalOp qo (Comp.pure a) so = Dist.pure (a, so) := rfl

@[simp] theorem evalReduction_pure {OpI I Sr So α : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RandState So (O q)) (a : α) (st : Sr × So) :
    OracleReduction.evalReduction evalOp qo (Comp.pure a) st = Dist.pure (a, st) := rfl

@[simp] theorem mapSecond_apply {α S₁ S₂ : Type} (f : S₁ → S₂) (a : α) (s : S₁) :
    mapSecond f (a, s) = (a, f s) := rfl

@[simp] theorem bindSecond_apply {α S₁ S₂ : Type} (f : S₁ → Dist S₂) (a : α) (s : S₁) :
    bindSecond f (a, s) = (f s).map (fun s' => (a, s')) := rfl

theorem dist_map_const {α β : Type} (d : Dist α) (b : β) :
    d.map (fun _ => b) = Dist.pure b := Dist.bind_const d (Dist.pure b)

theorem dist_bind_map_comm {α β γ : Type} (d₁ : Dist α) (d₂ : Dist β) (f : α → β → γ) :
    d₁.bind (fun a => d₂.map (fun b => f a b)) =
    d₂.bind (fun b => d₁.map (fun a => f a b)) :=
  Dist.bind_comm d₁ d₂ (fun a b => Dist.pure (f a b))

/-- `OracleReduction.identity` preserves signed distinguishing advantage. -/
theorem signedAdvantage_identity_applyToAdversary {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    signedAdvantage evalOp ((OracleReduction.identity Op O).applyToAdversary D) o₁ o₂ =
    signedAdvantage evalOp D o₁ o₂ := by
  unfold signedAdvantage
  rw [OracleReduction.applyToAdversary_identity_run, OracleReduction.applyToAdversary_identity_run]

/-- `winSum` over `WinAssumptions.empty` is always `0`. -/
theorem IndReductionBundle.winSum_empty {OpI IIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : IndReductionBundle Op IndAs WinAssumptions.empty O)
    (D : AdversaryComp Op O Bool) :
    B.winSum evalOp D = 0 := rfl

/-- `identity.compose r` has identical distinguishing advantage to `r`. -/
theorem signedAdvantage_identity_compose {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp (((OracleReduction.identity Op O₁).compose r).applyToAdversary D) o₁ o₂ =
    signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  unfold signedAdvantage
  rw [OracleReduction.applyToAdversary_compose, OracleReduction.applyToAdversary_identity_run,
      OracleReduction.applyToAdversary_identity_run]

/-- Absolute value of `reductionFamilyWeightedAdvantage` equals `weight * unsignedAdvantage` of the combined attack! -/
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
theorem signedAdvantage_oriented_false {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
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
theorem signedAdvantage_oriented_true {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    signedAdvantage evalOp (({ red := r, flip := true } : OrientedReduction Op O₁ O₂).applyToAdversary D) o₁ o₂ =
    -signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  have h := signedAdvantage_oriented_negate evalOp D ({ red := r, flip := false } : OrientedReduction Op O₁ O₂) o₁ o₂
  rw [signedAdvantage_oriented_false] at h
  exact h

/-- `WinReduction.ofOriented r` has the exact same `applyToAdversary` as `r`. -/
theorem winReduction_ofOriented_applyToAdversary {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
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

end ConstructiveReductions
