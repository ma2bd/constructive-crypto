import ConstructiveCrypto.Tactic.GameHopping

/-!
# Common Oracle-Specification & Reduction Helpers for Case Studies

Provides lightweight syntactic builders (`sampleAdv`, `sampleRed`, `queryAdv`, `queryRed`,
`getRed`, `setRed`), their `evalAdvState`/`evalRed` simplification lemmas, and standard
1-oracle (`singleSpec`) and 2-oracle (`pairSpec`) specifications.
-/

namespace ConstructiveCrypto

/-- Oracle specification with a single family of queries `Q` returning `R`. -/
abbrev singleSpec (Q R : Type) : OracleSpec Q := fun _ => R

/-- Oracle specification with two query interfaces: left (`Q₁ → R₁`) and right (`Q₂ → R₂`). -/
abbrev pairSpec (Q₁ R₁ Q₂ R₂ : Type) : OracleSpec (Q₁ ⊕ Q₂)
  | .inl _ => R₁
  | .inr _ => R₂

/-- Sample uniformly from any `ComputableSample α` inside `AdvComp`. -/
def sampleAdv {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (α : Type) [s : ComputableSample α] : AdvComp Op O α :=
  Comp.call (.rand (.uniformFin s.card s.card_pos)) (fun i => Comp.pure (s.decode i))

/-- Sample uniformly from any `ComputableSample α` inside `RedComp`. -/
def sampleRed {OpI I S : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (α : Type) [s : ComputableSample α] : RedComp Op O S α :=
  Comp.call (.rand (.uniformFin s.card s.card_pos)) (fun i => Comp.pure (s.decode i))

/-- Query the inner oracle `q` inside `AdvComp`. -/
def queryAdv {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (q : I) : AdvComp Op O (O q) :=
  Comp.call (.oracle q) Comp.pure

/-- Query the inner oracle `q` inside `RedComp`. -/
def queryRed {OpI I S : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (q : I) : RedComp Op O S (O q) :=
  Comp.call (.oracle q) Comp.pure

/-- Read the reduction's local state inside `RedComp`. -/
def getRed {OpI I S : Type} {Op : OracleSpec OpI} {O : OracleSpec I} : RedComp Op O S S :=
  Comp.call .getState Comp.pure

/-- Overwrite the reduction's local state inside `RedComp`. -/
def setRed {OpI I S : Type} {Op : OracleSpec OpI} {O : OracleSpec I} (s : S) : RedComp Op O S Unit :=
  Comp.call (.setState s) Comp.pure

/-- Build a stateless `OracleReduction` (state type `Unit`, pure initial state). -/
def statelessRed {OpI I₁ I₂ : Type} (Op : OracleSpec OpI)
    (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂)
    (queries : (q : I₂) → RedComp Op O₁ Unit (O₂ q)) : OracleReduction Op O₁ O₂ where
  stateType := Unit
  initialState := Comp.pure ()
  queries := queries

/-- Build a stateless `OracleImpl` (state type `Unit`, pure initial state). -/
def statelessImpl {I : Type} (O : OracleSpec I)
    (queries : (q : I) → Dist (O q)) : OracleImpl O where
  stateType := Unit
  initialState := Dist.pure ()
  queries q _ := (queries q).map (fun r => (r, ()))

/-! ### Semantic Evaluation Lemmas for Builders -/

@[simp] theorem evalAdvState_sampleAdv {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RState So (O q))
    (α : Type) [s : ComputableSample α] (so : So) :
    OracleReduction.evalAdvState evalOp qo (sampleAdv (Op := Op) (O := O) α) so =
    (ComputableSample.uniformDist α).map (fun a => (a, so)) := by
  simp only [sampleAdv, OracleReduction.evalAdvState, RandSpec.toDist,
    ComputableSample.uniformDist, Dist.map_map]
  rfl

@[simp] theorem evalAdvState_queryAdv {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So : Type} (qo : (q : I) → RState So (O q))
    (q : I) (so : So) :
    OracleReduction.evalAdvState evalOp qo (queryAdv (Op := Op) (O := O) q) so = qo q so := by
  simp only [queryAdv, OracleReduction.evalAdvState]
  exact Dist.bind_pure (qo q so)

@[simp] theorem evalRed_sampleRed {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RState So (O q))
    (α : Type) [s : ComputableSample α] (st : Sr × So) :
    OracleReduction.evalRed evalOp qo (sampleRed (Op := Op) (O := O) (S := Sr) α) st =
    (ComputableSample.uniformDist α).map (fun a => (a, st)) := by
  simp only [sampleRed, OracleReduction.evalRed, RandSpec.toDist,
    ComputableSample.uniformDist, Dist.map_map]
  rfl

@[simp] theorem evalRed_queryRed {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RState So (O q))
    (q : I) (st : Sr × So) :
    OracleReduction.evalRed evalOp qo (queryRed (Op := Op) (O := O) (S := Sr) q) st =
    (qo q st.2).map (fun p => (p.1, (st.1, p.2))) := rfl

@[simp] theorem evalRed_getRed {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RState So (O q)) (st : Sr × So) :
    OracleReduction.evalRed evalOp qo (getRed (Op := Op) (O := O) (S := Sr)) st =
    Dist.pure (st.1, st) := rfl

@[simp] theorem evalRed_setRed {OpI I Sr So : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RState So (O q)) (sr' : Sr) (st : Sr × So) :
    OracleReduction.evalRed evalOp qo (setRed (Op := Op) (O := O) (S := Sr) sr') st =
    Dist.pure ((), (sr', st.2)) := rfl

/-- Evaluating a `Comp.bind` inside `evalRed`. -/
theorem evalRed_bind {OpI I Sr So α β : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RState So (O q))
    (a : RedComp Op O Sr α) (f : α → RedComp Op O Sr β) (st : Sr × So) :
    OracleReduction.evalRed evalOp qo (a.bind f) st =
    (OracleReduction.evalRed evalOp qo a st).bind (fun p =>
      OracleReduction.evalRed evalOp qo (f p.1) p.2) := by
  induction a generalizing st with
  | pure x => rfl
  | call i k ih =>
    cases i with
    | oracle q =>
      simp only [Comp.call_bind, OracleReduction.evalRed, Dist.bind_assoc]
      apply congrArg (Dist.bind (qo q st.2))
      funext p; exact ih p.1 (st.1, p.2)
    | rand rd =>
      simp only [Comp.call_bind, OracleReduction.evalRed, Dist.bind_assoc]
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

@[simp] theorem evalAdvState_pure {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {So α : Type} (qo : (q : I) → RState So (O q)) (a : α) (so : So) :
    OracleReduction.evalAdvState evalOp qo (Comp.pure a) so = Dist.pure (a, so) := rfl

@[simp] theorem evalRed_pure {OpI I Sr So α : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (qo : (q : I) → RState So (O q)) (a : α) (st : Sr × So) :
    OracleReduction.evalRed evalOp qo (Comp.pure a) st = Dist.pure (a, st) := rfl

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
theorem advSigned_identity_applyToAdv {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdvComp Op O Bool) (o₁ o₂ : OracleImpl O) :
    advSigned evalOp ((OracleReduction.identity Op O).applyToAdv D) o₁ o₂ =
    advSigned evalOp D o₁ o₂ := by
  unfold advSigned
  rw [OracleReduction.applyToAdv_identity_run, OracleReduction.applyToAdv_identity_run]

/-- `winSum` over `WinAssumptions.empty` is always `0`. -/
theorem IndReductionBundle.winSum_empty {OpI IIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : IndReductionBundle Op IndAs WinAssumptions.empty O)
    (D : AdvComp Op O Bool) :
    B.winSum evalOp D = 0 := rfl

/-- `identity.comp r` has identical distinguishing advantage to `r`. -/
theorem advSigned_identity_comp {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdvComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    advSigned evalOp (((OracleReduction.identity Op O₁).comp r).applyToAdv D) o₁ o₂ =
    advSigned evalOp (r.applyToAdv D) o₁ o₂ := by
  unfold advSigned
  rw [OracleReduction.applyToAdv_comp, OracleReduction.applyToAdv_identity_run,
      OracleReduction.applyToAdv_identity_run]

/-- Absolute value of `redFamilyWeightedAdv` equals `weight * advUnsigned` of the combined attack! -/
theorem redFamilyWeightedAdv_abs_combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : RedFamily Op O₁ O₂) (hw : 0 < rf.weight)
    (D : AdvComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    (redFamilyWeightedAdv evalOp rf D o₁ o₂).abs =
    (rf.weight : Rat) * advUnsigned evalOp ((rf.combine hw).applyToAdv D) o₁ o₂ := by
  unfold redFamilyWeightedAdv
  simp only [hw, ↓reduceDIte]
  exact rat_abs_mul_nonneg (rat_natCast_nonneg _) _

/-- Oriented reduction with `flip = false` has the exact same signed advantage as `r.red`. -/
theorem advSigned_oriented_false {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdvComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    advSigned evalOp (({ red := r, flip := false } : OrientedReduction Op O₁ O₂).applyToAdv D) o₁ o₂ =
    advSigned evalOp (r.applyToAdv D) o₁ o₂ := by
  unfold OrientedReduction.applyToAdv
  simp only [Bool.false_eq_true, ↓reduceIte]
  have h : (r.applyToAdv D).map (fun b => b) = r.applyToAdv D := Comp.bind_pure _
  rw [h]

/-- Oriented reduction with `flip = true` negates the signed advantage of `r.red`. -/
theorem advSigned_oriented_true {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂)
    (D : AdvComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    advSigned evalOp (({ red := r, flip := true } : OrientedReduction Op O₁ O₂).applyToAdv D) o₁ o₂ =
    -advSigned evalOp (r.applyToAdv D) o₁ o₂ := by
  have h := advSigned_oriented_negate evalOp D ({ red := r, flip := false } : OrientedReduction Op O₁ O₂) o₁ o₂
  rw [advSigned_oriented_false] at h
  exact h

/-- `WinReduction.ofOriented r` has the exact same `applyToAdv` as `r`. -/
theorem winReduction_ofOriented_applyToAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) (D : AdvComp Op O₂ Bool) :
    (WinReduction.ofOriented r).applyToAdv D = r.applyToAdv D := by
  unfold WinReduction.ofOriented WinReduction.applyToAdv OrientedReduction.applyToAdv
    OracleReduction.applyToAdv
  simp only [Comp.map, Comp.bind_assoc, Comp.pure_bind]

/-- Exact transitivity of `ObsEq` (`0 + 0 = 0`). -/
theorem obsEq_trans {I : Type} {O : OracleSpec I} {o₁ o₂ o₃ : OracleImpl O}
    (h₁ : ObsEq o₁ o₂) (h₂ : ObsEq o₂ o₃) : ObsEq o₁ o₃ := by
  intro OpI Op evalOp D hD
  have h := ObsClose.trans h₁ h₂ evalOp D hD
  have hz : (0 : Rat) + 0 = 0 := by grind
  rw [hz] at h
  exact h

end ConstructiveCrypto
