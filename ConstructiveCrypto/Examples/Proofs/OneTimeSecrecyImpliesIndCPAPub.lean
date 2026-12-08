import ConstructiveCrypto.Examples.Defs.PubEnc

/-!
# Case Study 6: `OneTimeSecrecy → IndCpaPub` (Query-Bounded `q`-Step Hybrid)

Hopscotch parity proof (`OneTimeSecrecyImpliesIndCPAPub`): proves that any public-key encryption
scheme `E` satisfying 1-message `OneTimeSecrecy` also satisfies multi-message `IndCpaPub` against
any `q`-query adversary, using:
- `IndProof.longSequence q (.ofNat q)` (parameterized hybrid chain)
- `CorrectAbstractionB` (indexed query-bounded state abstraction)
- Compiles to a single 0-`Classical.choice` reduction `ots_to_indCpaPub_red` that uniformly
  samples a hybrid index `i ← Fin q` and embeds the `OneTimeSecrecy` challenge into query `i`!
-/

namespace ConstructiveCrypto.Examples

section OtsToIndCpaPub

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Hybrid oracle `H_k` (`k : Fin (q + 1)`): answers the first `k` encryption queries with `m₁`
and all subsequent encryption queries with `m₀`. -/
def otsHybridOracle {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) (k : Fin (q + 1)) :
    OracleImpl (PubLoRSpec PK M C) where
  stateType := PK × Nat
  initialState := (ComputableSample.uniformDist KR).map (fun kr => ((E.keygen kr).1, 0))
  queries query st :=
    match query with
    | .inl () => Dist.pure (st.1, st)
    | .inr p  =>
      let m := if st.2 < k.val then p.2 else p.1
      (ComputableSample.uniformDist ER).map (fun r => (E.enc st.1 m r, (st.1, st.2 + 1)))

/-- Explicit computable reduction for hybrid step `i : Fin q`:
forwards `getPK`; on encryption query `cnt`:
- `cnt < i`: encrypts `p.2` locally using `getPK`
- `cnt = i`: embeds the inner `OneTimeSecrecy` challenge `p`
- `cnt > i`: encrypts `p.1` locally using `getPK`. -/
def otsToIndCpaPubStepRed {PK SK M KR ER C : Type} [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) (i : Fin q) :
    OracleReduction Op (pairSpec Unit PK (M × M) (Option C)) (PubLoRSpec PK M C) where
  stateType := Nat
  initialState := Comp.pure 0
  queries query :=
    match query with
    | .inl () => queryRed (Sum.inl ())
    | .inr p  =>
      getRed.bind fun cnt =>
      (setRed (cnt + 1)).bind fun _ =>
      if cnt < i.val then
        (queryRed (Sum.inl ())).bind fun pk =>
        (sampleRed ER).bind fun r =>
        Comp.pure (E.enc pk p.2 r)
      else if cnt = i.val then
        (queryRed (Sum.inr p)).bind fun opt =>
        match opt with
        | some c => Comp.pure c
        | none =>
          (queryRed (Sum.inl ())).bind fun pk =>
          (sampleRed ER).bind fun r =>
          Comp.pure (E.enc pk p.1 r)
      else
        (queryRed (Sum.inl ())).bind fun pk =>
        (sampleRed ER).bind fun r =>
        Comp.pure (E.enc pk p.1 r)

/-- Standalone 0-`Classical.choice` reduction family of weight `q` from `IndCpaPub` to
`OneTimeSecrecy`. -/
def ots_to_indCpaPub_family {PK SK M KR ER C : Type} [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) :
    RedFamily Op (pairSpec Unit PK (M × M) (Option C)) (PubLoRSpec PK M C) :=
  RedFamily.family q (fun i => RedFamily.single { red := otsToIndCpaPubStepRed E q i, flip := false })

/-- Helper: `ots_to_indCpaPub_family E q` has weight `q`. -/
theorem ots_to_indCpaPub_family_weight {PK SK M KR ER C : Type} [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) :
    (ots_to_indCpaPub_family (Op := Op) E q).weight = q := by
  have hsum : ∀ n : Nat, RedFamily.sumFinNat n (fun _ => 1) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp only [RedFamily.sumFinNat, ih]
  exact hsum q

/-- Standalone 0-`Classical.choice` combined attack against `OneTimeSecrecy` (for `0 < q`):
uniformly picks `i ← Fin q` and runs `otsToIndCpaPubStepRed E q i`! -/
def ots_to_indCpaPub_red {PK SK M KR ER C : Type} [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) (hq : 0 < q) :
    WinReduction Op (pairSpec Unit PK (M × M) (Option C)) (PubLoRSpec PK M C) Bool Bool :=
  (ots_to_indCpaPub_family E q).combine (by rw [ots_to_indCpaPub_family_weight]; exact hq)

#audit_constructive ots_to_indCpaPub_red

/-- Helper: for each `i : Fin q` and bit `b : Bool`, `otsHybridOracle q (if b then i.succ else i.castSucc)`
is **exact** `ObsEq` to `otsToIndCpaPubStepRed i ◇ E.otsOracle b` via the deterministic state
abstraction `(pk, cnt) ↦ (cnt, (pk, decide (i.val < cnt)))`! -/
private theorem ots_step_obsEq {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) (i : Fin q) (b : Bool) :
    ObsEq (otsHybridOracle E q (if b then i.succ else i.castSucc))
      ((otsToIndCpaPubStepRed (Op := Op) E q i).apply evalOp (E.otsOracle b)) := by
  obs_eq_by_abstraction (fun st : PK × Nat => (st.2, (st.1, decide (i.val < st.2))))
  refine ⟨?_, ?_⟩
  · simp only [otsHybridOracle, OracleReduction.apply, otsToIndCpaPubStepRed, PubEnc.otsOracle,
      evalAdvState_pure, Dist.map_map, Nat.not_lt_zero, decide_false]
    rfl
  · intro query ⟨pk, cnt⟩
    cases query with
    | inl u => cases u; rfl
    | inr pr =>
      by_cases hlt : cnt < i.val
      · have hltB : cnt < (if b then i.succ else i.castSucc).val := by
          cases b <;> dsimp [Fin.succ, Fin.castSucc] <;> omega
        have hdec1 : decide (i.val < cnt) = false := by simp; omega
        have hdec2 : decide (i.val < cnt + 1) = false := by simp; omega
        simp only [otsHybridOracle, OracleReduction.apply, otsToIndCpaPubStepRed, PubEnc.otsOracle,
          evalRed_bind, evalRed_getRed, evalRed_setRed, evalRed_queryRed, evalRed_sampleRed,
          hlt, hltB, hdec1, ↓reduceIte, Dist.pure_bind, Dist.map_pure, Dist.bind_map, Dist.map_map]
        apply congrArg (Dist.bind (ComputableSample.uniformDist ER))
        funext r
        dsimp only [mapSecond]; rw [hdec2]; rfl
      · by_cases heq : cnt = i.val
        · subst heq
          have hdec2 : decide (i.val < i.val + 1) = true := by simp
          cases b with
          | false =>
            have hnlt : ¬ (i.val < (Fin.castSucc i).val) := by dsimp [Fin.castSucc]; omega
            simp only [otsHybridOracle, OracleReduction.apply, otsToIndCpaPubStepRed, PubEnc.otsOracle,
              evalRed_bind, evalRed_getRed, evalRed_setRed, evalRed_queryRed, hlt, hnlt,
              decide_false, Bool.false_eq_true, ↓reduceIte, Dist.pure_bind, Dist.bind_map,
              Dist.map_map]
            apply congrArg (Dist.bind (ComputableSample.uniformDist ER))
            funext r
            dsimp only [mapSecond]; rw [hdec2]; rfl
          | true =>
            have hltS : i.val < (Fin.succ i).val := by dsimp [Fin.succ]; omega
            simp only [otsHybridOracle, OracleReduction.apply, otsToIndCpaPubStepRed, PubEnc.otsOracle,
              evalRed_bind, evalRed_getRed, evalRed_setRed, evalRed_queryRed, hlt, hltS,
              decide_false, Bool.false_eq_true, ↓reduceIte, Dist.pure_bind, Dist.bind_map,
              Dist.map_map]
            apply congrArg (Dist.bind (ComputableSample.uniformDist ER))
            funext r
            dsimp only [mapSecond]; rw [hdec2]; rfl
        · have hnltB : ¬ (cnt < (if b then i.succ else i.castSucc).val) := by
            cases b <;> dsimp [Fin.succ, Fin.castSucc] <;> omega
          have hdec1 : decide (i.val < cnt) = true := by simp; omega
          have hdec2 : decide (i.val < cnt + 1) = true := by simp; omega
          simp only [otsHybridOracle, OracleReduction.apply, otsToIndCpaPubStepRed, PubEnc.otsOracle,
            evalRed_bind, evalRed_getRed, evalRed_setRed, evalRed_queryRed, evalRed_sampleRed,
            hlt, heq, hnltB, hdec1, ↓reduceIte, Dist.pure_bind, Dist.map_pure, Dist.bind_map,
            Dist.map_map]
          apply congrArg (Dist.bind (ComputableSample.uniformDist ER))
          funext r
          dsimp only [mapSecond]; rw [hdec2]; rfl

/-- Helper: `E.indCpaPubOracle true` is `ObsEqBounded (.ofNat q)` to `otsHybridOracle q (Fin.last q)`
via indexed bounded abstraction `f k pk := (pk, q - k)`! -/
private theorem ots_last_obsEqBounded {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) :
    ObsEqBounded (E.indCpaPubOracle true) (otsHybridOracle E q (Fin.last q)) (.ofNat q) := by
  apply obsEqBounded_of_correctAbstractionB _ _ (fun k (pk : PK) => (pk, q - k)) q
  refine ⟨?_, ?_⟩
  · simp only [PubEnc.indCpaPubOracle, otsHybridOracle, Nat.sub_self, Dist.map_map]
  · intro query k hk pk
    cases query with
    | inl u =>
      cases u
      right
      rfl
    | inr pr =>
      left
      have hlt : q - (k + 1) < (Fin.last q).val := by simp [Fin.last]; omega
      have hsub : q - (k + 1) + 1 = q - k := by omega
      simp only [PubEnc.indCpaPubOracle, otsHybridOracle, ↓reduceIte, hlt, hsub, Dist.map_map]
      rfl

/-- Game-hopping proof: `OneTimeSecrecy E → IndCpaPub E` for any `q`-query adversary! -/
def ots_to_indCpaPub_proof {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) :
    IndProof evalOp
      (IndAssumptions.single (E.otsOracle false) (E.otsOracle true))
      WinAssumptions.empty (.ofNat q)
      (E.indCpaPubOracle false) (E.indCpaPubOracle true) := by
  refine IndProof.longStep q (otsHybridOracle E q) _ _ ?_ ?_ ?_
  · -- Start: `indCpaPubOracle false ≈ otsHybridOracle q 0` (projecting `(pk, cnt) ↦ pk`!)
    by_abstraction ← (fun st : PK × Nat => st.1)
    refine ⟨?_, ?_⟩
    · simp only [PubEnc.indCpaPubOracle, otsHybridOracle, Dist.map_map]
    · intro query ⟨pk, cnt⟩
      cases query with
      | inl u => cases u; rfl
      | inr pr =>
        simp only [PubEnc.indCpaPubOracle, otsHybridOracle, Bool.false_eq_true, ↓reduceIte,
          Fin.val_zero, Nat.not_lt_zero, Dist.map_map]
        rfl
  · -- End: `otsHybridOracle q (Fin.last q) ≈ indCpaPubOracle true` (for `≤ q` queries)
    exact IndProof.ofObsEqBounded (ObsClose.symm (ots_last_obsEqBounded E q))
  · -- Step `i : Fin q`: `otsHybridOracle q i.castSucc ≈ otsHybridOracle q i.succ`
    intro i
    game_hopping [
      otsHybridOracle E q i.castSucc,
      (otsToIndCpaPubStepRed (Op := Op) E q i).apply evalOp (E.otsOracle false),
      (otsToIndCpaPubStepRed (Op := Op) E q i).apply evalOp (E.otsOracle true),
      otsHybridOracle E q i.succ
    ]
    · exact IndProof.ofObsEq (ots_step_obsEq E q i false)
    · exact IndProof.ofObsEq (ObsClose.symm (ots_step_obsEq E q i true))

/-- Concrete security bound: for every `q`-query distinguisher `D` (`0 < q`),
`adv(D, IndCpaPub) ≤ q * adv(ots_to_indCpaPub_red D, OneTimeSecrecy)`. -/
theorem ots_to_indCpaPub_security {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER]
    (E : PubEnc PK SK M KR ER C) (q : Nat) (hq : 0 < q)
    (D : AdvComp Op (PubLoRSpec PK M C) Bool) (hD : AdvQueryLe (.ofNat q) D) :
    advUnsigned evalOp D (E.indCpaPubOracle false) (E.indCpaPubOracle true) ≤
    (q : Rat) * advUnsigned evalOp ((ots_to_indCpaPub_red (Op := Op) E q hq).applyToAdv D)
      (E.otsOracle false) (E.otsOracle true) := by
  have hs := computationalSoundness_ind (ots_to_indCpaPub_proof (evalOp := evalOp) E q) D hD
  let rf := ots_to_indCpaPub_family (Op := Op) E q
  have hrw : (compileInd (ots_to_indCpaPub_proof (evalOp := evalOp) E q)).indUnsignedSum evalOp D =
      (redFamilyWeightedAdv evalOp rf D (E.otsOracle false) (E.otsOracle true)).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, ots_to_indCpaPub_proof, IndProof.longStep,
      compileInd, IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.rcomp,
      IndReductionBundle.family, IndAssumptions.single, IndProof.ofObsEq, IndProof.ofObsEqBounded,
      IndProof.reductionTop, rf, ots_to_indCpaPub_family]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      redFamilyWeightedAdv_append, redFamilyWeightedAdv_empty, redFamilyWeightedAdv_family,
      redFamilyWeightedAdv_rcomp, redFamilyWeightedAdv_single, OrientedReduction.identity,
      advSigned_oriented_false, advSigned_identity_applyToAdv]
    have h0 : ∀ x : Rat, (0 + (x + 0)).abs + 0 = x.abs := fun x => by grind
    rw [h0]
    congr 1
    apply sumRat_congr; intro i _
    grind
  have hwin : (compileInd (ots_to_indCpaPub_proof (evalOp := evalOp) E q)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (ots_to_indCpaPub_proof (evalOp := evalOp) E q)).statLoss = 0 := by
    dsimp only [ots_to_indCpaPub_proof, IndProof.longStep, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.rcomp, IndReductionBundle.family,
      IndProof.ofObsEq, IndProof.ofObsEqBounded, IndProof.reductionTop]
    have hzero : sumRat ((List.finRange q).map fun _ => (0 : Rat) + ((0 : Rat) + (0 : Rat))) = 0 := by
      have hz : (fun _ : Fin q => (0 : Rat) + ((0 : Rat) + (0 : Rat))) = (fun _ => 0) := by
        funext _; grind
      rw [hz, sumRat_map_const]; grind
    rw [hzero]; grind
  rw [hrw, hwin, hstat] at hs
  have hwtPos : 0 < rf.weight := by rw [ots_to_indCpaPub_family_weight]; exact hq
  have habs := redFamilyWeightedAdv_abs_combine evalOp rf hwtPos D
    (E.otsOracle false) (E.otsOracle true)
  rw [habs, ots_to_indCpaPub_family_weight] at hs
  change advUnsigned evalOp D _ _ ≤ (q : Rat) * advUnsigned evalOp ((rf.combine hwtPos).applyToAdv D) _ _
  grind

end OtsToIndCpaPub

end ConstructiveCrypto.Examples
