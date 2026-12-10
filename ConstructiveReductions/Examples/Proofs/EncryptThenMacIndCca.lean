import ConstructiveReductions.Examples.Defs.MAC

/-!
# Case Study 8: Encrypt-then-MAC `IND-CCA` from `IND-CPA` + `MAC-UF`

Hopscotch parity proof (`EncryptThenMacIndCca`): proves that `encryptThenMac E M` is `IND-CCA`
secure assuming `IndCpa E` and `MACUnforgeability M`.

Crucially, unlike Hopscotch (which outputs separate `(posList, negList)` subtracted MAC
reductions), our oriented-reduction compiler unifies BOTH the forward (`b = false`) and
flipped (`b = true`) MAC reductions into a **single explicit computable positive-weight attack**
`etm_mac_red` (weight 2) alongside `etm_indCpa_red` (weight 1), giving:
`adv(D, IND-CCA) ≤ adv(etm_indCpa_red D, IND-CPA) + 2 * adv(etm_mac_red D, MAC-UF)`!
-/

namespace ConstructiveReductions.Examples

section EncryptThenMac

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Multi-assumption suite `(IndCpa E) ⊕ᵢ (MACUnforgeability M)`. -/
def etmAssumptions {Ke Km Msg Rand Cipher Tag : Type}
    [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Km] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag) :
    IndAssumptions (Unit ⊕ Unit) :=
  IndAssumptions.single (E.indCpaOracle false) (E.indCpaOracle true) ⊕ᵢ
  IndAssumptions.single M.realUFOracle M.idealUFOracle

/-- Reduction from `IndCca (encryptThenMac E M)` to `MACUnforgeability M` for fixed challenge bit `b`:
- Samples encryption key `k_e` at setup and tracks challenge ciphertexts `List (Cipher × Tag)`.
- On `.inl (m₀, m₁)`: encrypts `m_b` with `k_e`, queries `M.sign` for tag `t`, records `(c, t)`.
- On `.inr (c, t)`: if `(c, t)` is a challenge ciphertext returns `none`; otherwise queries
  `M.verify (c, t)` and if `true` returns `E.dec k_e c`, else `none`. -/
def etmMacOracleRed {Ke Msg Rand Cipher Tag : Type} [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (b : Bool) :
    OracleReduction Op (MACSpec Cipher Tag) (IndCcaSpec Msg (Cipher × Tag)) where
  stateType := Ke × List (Cipher × Tag)
  initialState := (AdversaryComp.sample Ke).bind fun ke => Comp.pure (ke, [])
  queries q :=
    match q with
    | .inl p =>
      ReductionComp.get.bind fun st =>
      (ReductionComp.sample Rand).bind fun r =>
      let m := if b then p.2 else p.1
      let c := E.enc st.1 m r
      (ReductionComp.query (Sum.inl c)).bind fun t =>
      (ReductionComp.set (st.1, (c, t) :: st.2)).bind fun _ =>
      Comp.pure (c, t)
    | .inr ct =>
      ReductionComp.get.bind fun st =>
      if ct ∈ st.2 then Comp.pure none
      else
        (ReductionComp.query (Sum.inr ct)).bind fun (ok : Bool) =>
        if ok then Comp.pure (E.dec st.1 ct.1)
        else Comp.pure none

/-- Reduction from `IndCca (encryptThenMac E M)` to `IndCpa E`:
- Samples MAC key `k_m` at setup.
- On `.inl (m₀, m₁)`: queries `E`'s LoR oracle for `c` and authenticates `c` with `M.tag k_m c`.
- On `.inr ct`: always returns `none` (valid once MAC verification has been hopped to ideal!). -/
def etmCpaOracleRed {Km Msg Cipher Tag : Type} [ComputableSample Km]
    (M : MAC Km Cipher Tag) :
    OracleReduction Op (LoRSpec Msg Cipher) (IndCcaSpec Msg (Cipher × Tag)) where
  stateType := Km
  initialState := AdversaryComp.sample Km
  queries q :=
    match q with
    | .inl p =>
      ReductionComp.get.bind fun km =>
      (ReductionComp.query p).bind fun c =>
      Comp.pure (c, M.tag km c)
    | .inr _ =>
      Comp.pure none

/-- Standalone 0-`Classical.choice` `IND-CPA` attack extracted from the EtM proof (weight 1). -/
def etm_indCpa_red {Km Msg Cipher Tag : Type} [ComputableSample Km]
    (M : MAC Km Cipher Tag) :
    WinReduction Op (LoRSpec Msg Cipher) (IndCcaSpec Msg (Cipher × Tag)) Bool Bool :=
  WinReduction.ofOriented { red := etmCpaOracleRed M, flip := false }

/-- Standalone 0-`Classical.choice` `MAC-UF` attack extracted from the EtM proof (weight 2:
uniformly picks between `etmMacOracleRed E false` and bit-flipped `etmMacOracleRed E true`). -/
def etm_mac_red {Ke Msg Rand Cipher Tag : Type} [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) :
    WinReduction Op (MACSpec Cipher Tag) (IndCcaSpec Msg (Cipher × Tag)) Bool Bool :=
  (ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := etmMacOracleRed E false, flip := false })
    (ReductionFamily.single (Op := Op) { red := etmMacOracleRed E true,  flip := true  })).combine
    (by simp [ReductionFamily.weight])

#audit_constructive etm_indCpa_red
#audit_constructive etm_mac_red

/-- Helper: in `etmMacOracleRed E b ◇ M.realUFOracle`, the MAC query log is ALWAYS identical to
the challenge ciphertext list, so `(c, t) ∈ chalLog` implies `(c, t) ∈ macLog`!
We prove exact observational equivalence `(encryptThenMac E M).indCcaOracle b ≈ etmMacOracleRed E b ◇ M.realUFOracle`
via `CorrectAbstraction` on `(ke, km, log) ↦ ((ke, log), (km, log))`! -/
private theorem etm_real_hop {Ke Km Msg Rand Cipher Tag : Type}
    [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Km] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag) (b : Bool) :
    ObsEq ((encryptThenMac E M).indCcaOracle b)
      ((etmMacOracleRed (Op := Op) E b).apply evalOp M.realUFOracle) := by
  obs_eq_by_abstraction (fun st : (Ke × Km) × List (Cipher × Tag) =>
    ((st.1.1, st.2), (st.1.2, st.2)))
  refine ⟨?_, ?_⟩
  · simp only [SymEnc.indCcaOracle, OracleReduction.apply, etmMacOracleRed, MAC.realUFOracle,
      ComputableSample.uniformDist_prod, OracleReduction.evalAdversaryState_bind,
      evalAdversaryState_sample, evalAdversaryState_pure, Dist.map_bind, Dist.map_map]
    exact dist_bind_map_comm (ComputableSample.uniformDist Ke) (ComputableSample.uniformDist Km)
      (fun ke km => ((ke, []), (km, [])))
  · intro q ⟨⟨ke, km⟩, log⟩
    cases q with
    | inl p =>
      simp only [SymEnc.indCcaOracle, encryptThenMac, OracleReduction.apply, etmMacOracleRed,
        MAC.realUFOracle, evalReduction_bind, evalReduction_get, evalReduction_sample,
        Dist.map_map, Dist.pure_bind]
      rfl
    | inr ct =>
      rcases ct with ⟨c, t⟩
      simp only [SymEnc.indCcaOracle, encryptThenMac, OracleReduction.apply, etmMacOracleRed,
        MAC.realUFOracle, evalReduction_bind, evalReduction_get, Dist.pure_bind]
      by_cases hmem : (c, t) ∈ log
      · simp only [hmem, ↓reduceIte]; rfl
      · simp only [hmem, ↓reduceIte]
        rw [evalReduction_bind, evalReduction_query]
        simp only [hmem, ↓reduceIte, Dist.map_pure, Dist.pure_bind]
        cases hok : M.verify km c t <;> rfl

/-- Helper: `etmMacOracleRed E b ◇ M.idealUFOracle ≈ etmCpaOracleRed M ◇ E.indCpaOracle b`! -/
private theorem etm_ideal_hop {Ke Km Msg Rand Cipher Tag : Type}
    [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Km] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag) (b : Bool) :
    ObsEq ((etmMacOracleRed (Op := Op) E b).apply evalOp M.idealUFOracle)
      ((etmCpaOracleRed (Op := Op) M).apply evalOp (E.indCpaOracle b)) := by
  obs_eq_by_abstraction (fun st : (Ke × List (Cipher × Tag)) × (Km × List (Cipher × Tag)) =>
    (st.2.1, st.1.1))
  refine ⟨?_, ?_⟩
  · simp only [OracleReduction.apply, etmMacOracleRed, etmCpaOracleRed, MAC.idealUFOracle,
      SymEnc.indCpaOracle, OracleReduction.evalAdversaryState_bind, evalAdversaryState_sample,
      evalAdversaryState_pure, Dist.map_bind]
    exact dist_bind_map_comm (ComputableSample.uniformDist Km) (ComputableSample.uniformDist Ke)
      (fun km ke => (km, ke))
  · intro q ⟨⟨ke, log₁⟩, ⟨km, log₂⟩⟩
    cases q with
    | inl p =>
      simp only [OracleReduction.apply, etmMacOracleRed, etmCpaOracleRed, MAC.idealUFOracle,
        SymEnc.indCpaOracle, evalReduction_bind, evalReduction_get, evalReduction_sample, evalReduction_query,
        Dist.map_bind, Dist.map_map, Dist.pure_bind]
      rfl
    | inr ct =>
      rcases ct with ⟨c, t⟩
      simp only [OracleReduction.apply, etmMacOracleRed, etmCpaOracleRed, MAC.idealUFOracle,
        SymEnc.indCpaOracle, evalReduction_bind, evalReduction_get, Dist.pure_bind]
      by_cases hmem : (c, t) ∈ log₁
      · simp only [hmem, ↓reduceIte]; rfl
      · simp only [hmem, ↓reduceIte]
        rw [evalReduction_bind, evalReduction_query]
        simp only [Dist.map_pure, Dist.pure_bind]; rfl

/-- Game-hopping proof: `IND-CPA(E) + MAC-UF(M) → IND-CCA(encryptThenMac E M)`. -/
def etm_indCca_proof {Ke Km Msg Rand Cipher Tag : Type}
    [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Km] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag) :
    IndProof evalOp (etmAssumptions E M) WinAssumptions.empty .top
      ((encryptThenMac E M).indCcaOracle false)
      ((encryptThenMac E M).indCcaOracle true) := by
  game_hopping [
    (encryptThenMac E M).indCcaOracle false,
    (etmMacOracleRed (Op := Op) E false).apply evalOp M.realUFOracle,
    (etmMacOracleRed (Op := Op) E false).apply evalOp M.idealUFOracle,
    (etmCpaOracleRed (Op := Op) M).apply evalOp (E.indCpaOracle false),
    (etmCpaOracleRed (Op := Op) M).apply evalOp (E.indCpaOracle true),
    (etmMacOracleRed (Op := Op) E true).apply evalOp M.idealUFOracle,
    (etmMacOracleRed (Op := Op) E true).apply evalOp M.realUFOracle,
    (encryptThenMac E M).indCcaOracle true
  ]
  · exact IndProof.ofObsEq (etm_real_hop E M false)
  · exact IndProof.ofObsEq (etm_ideal_hop E M false)
  · exact IndProof.ofObsEq (ObsClose.symm (etm_ideal_hop E M true))
  · exact IndProof.ofObsEq (ObsClose.symm (etm_real_hop E M true))

/-- Concrete security bound for Encrypt-then-MAC:
`adv(D, IND-CCA) ≤ adv(etm_indCpa_red D, IND-CPA) + 2 * adv(etm_mac_red D, MAC-UF)`! -/
theorem etm_indCca_security {Ke Km Msg Rand Cipher Tag : Type}
    [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Km] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag)
    (D : AdversaryComp Op (IndCcaSpec Msg (Cipher × Tag)) Bool) :
    unsignedAdvantage evalOp D ((encryptThenMac E M).indCcaOracle false)
      ((encryptThenMac E M).indCcaOracle true) ≤
    unsignedAdvantage evalOp ((etm_indCpa_red (Op := Op) M).applyToAdversary D)
      (E.indCpaOracle false) (E.indCpaOracle true) +
    (2 : Rat) * unsignedAdvantage evalOp ((etm_mac_red (Op := Op) E).applyToAdversary D)
      M.realUFOracle M.idealUFOracle := by
  have hs := computationalSoundness_ind (etm_indCca_proof (evalOp := evalOp) E M) D
    (Comp.QueryLe.top _ D)
  let rfMac : ReductionFamily Op (MACSpec Cipher Tag) (IndCcaSpec Msg (Cipher × Tag)) :=
    ReductionFamily.append
      (ReductionFamily.single { red := etmMacOracleRed E false, flip := false })
      (ReductionFamily.single { red := etmMacOracleRed E true,  flip := true  })
  have hrw : (compileInd (etm_indCca_proof (evalOp := evalOp) E M)).indUnsignedSum evalOp D =
      unsignedAdvantage evalOp ((etm_indCpa_red (Op := Op) M).applyToAdversary D)
        (E.indCpaOracle false) (E.indCpaOracle true) +
      (reductionFamilyWeightedAdvantage evalOp rfMac D M.realUFOracle M.idealUFOracle).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, etm_indCca_proof, compileInd,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.flip, etmAssumptions, IndAssumptions.oplus, IndAssumptions.single,
      IndProof.ofObsEq, IndProof.reductionTop, etm_indCpa_red]
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      sumRat_cons, sumRat_nil, ↓reduceDIte, reduceCtorEq,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
      reductionFamilyWeightedAdvantage_flip, reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true, signedAdvantage_identity_applyToAdversary,
      winReduction_ofOriented_applyToAdversary, rfMac]
    unfold unsignedAdvantage
    rw [signedAdvantage_oriented_false]
    have h1 : ∀ a b : Rat, (0 + (0 + (0 + (a + (0 + (0 + 0)))))).abs = a.abs := fun a _ => by grind
    have h2 : ∀ x y : Rat, (0 + (x + (0 + (0 + (0 + (-y + 0)))))).abs = (x + -y).abs := fun x y => by grind
    have h0 : ∀ a b : Rat, a + (b + 0) = a + b := fun a b => by grind
    rw [h0]
    congr 1
    · exact h1 _ 0
    · exact h2 _ _
  have hwin : (compileInd (etm_indCca_proof (evalOp := evalOp) E M)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (etm_indCca_proof (evalOp := evalOp) E M)).statLoss = 0 := by
    dsimp only [etm_indCca_proof, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndReductionBundle.flip,
      IndProof.ofObsEq, IndProof.reductionTop]
    grind
  rw [hrw, hwin, hstat] at hs
  have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp rfMac (by simp [rfMac, ReductionFamily.weight]) D
    M.realUFOracle M.idealUFOracle
  rw [habs] at hs
  have hwt : (rfMac.weight : Rat) = 2 := rfl
  rw [hwt] at hs
  change unsignedAdvantage evalOp D _ _ ≤ _ + (2 : Rat) * unsignedAdvantage evalOp ((rfMac.combine _).applyToAdversary D) _ _
  grind

end EncryptThenMac

end ConstructiveReductions.Examples
