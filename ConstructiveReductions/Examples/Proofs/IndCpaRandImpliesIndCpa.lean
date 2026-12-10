import ConstructiveReductions.Examples.Defs.SymEnc

/-!
# Case Study 3: `IND-CPA-Rand → IND-CPA`

Hopscotch parity proof (`IndCpaRandImpliesIndCpa`): proves that any symmetric encryption scheme
with pseudorandom ciphertexts (`IndCpaRand`) satisfies Left-or-Right `IndCpa`, compiling to a
single positive-weight 2-branch attack `indCpaRand_to_indCpa_red` (unifying the forward left-branch
reduction and bit-flipped right-branch reduction!).
-/

namespace ConstructiveReductions.Examples

section IndCpaRandToIndCpa

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Stateless reduction projecting `(m₀, m₁)` to `m₀` (if `b = false`) or `m₁` (if `b = true`). -/
def lorProjectRed (Msg Cipher : Type) (b : Bool) :
    OracleReduction Op (SymEncSpec Msg Cipher) (LoRSpec Msg Cipher) :=
  OracleReduction.stateless Op (SymEncSpec Msg Cipher) (LoRSpec Msg Cipher) fun p =>
    ReductionComp.query (if b then p.2 else p.1)

/-- Standalone 0-`Classical.choice` reduction program from `IndCpa` to `IndCpaRand`:
flips a fair coin to choose between projecting to `m₀` (unflipped) and projecting to `m₁`
(with bit-flipped output!). -/
def indCpaRand_to_indCpa_red (Msg Cipher : Type) :
    WinReduction Op (SymEncSpec Msg Cipher) (LoRSpec Msg Cipher) Bool Bool :=
  (ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := lorProjectRed Msg Cipher false, flip := false })
    (ReductionFamily.single (Op := Op) { red := lorProjectRed Msg Cipher true,  flip := true  })).combine
    (by simp [ReductionFamily.weight])

#audit_constructive indCpaRand_to_indCpa_red

/-- Game-hopping proof: `IndCpaRand E → IndCpa E`. -/
def indCpaRand_to_indCpa_proof {K M R C : Type}
    [ComputableSample K] [ComputableSample R] [ComputableSample C]
    (E : SymEnc K M R C) :
    IndProof evalOp (IndAssumptions.single E.realOracle (SymEnc.idealRandOracle M C))
      WinAssumptions.empty .top
      (E.indCpaOracle false) (E.indCpaOracle true) := by
  game_hopping [
    E.indCpaOracle false,
    (lorProjectRed (Op := Op) M C false).apply evalOp E.realOracle,
    (lorProjectRed (Op := Op) M C false).apply evalOp (SymEnc.idealRandOracle M C),
    (lorProjectRed (Op := Op) M C true).apply evalOp (SymEnc.idealRandOracle M C),
    (lorProjectRed (Op := Op) M C true).apply evalOp E.realOracle,
    E.indCpaOracle true
  ]
  · -- Hop 1: `indCpaOracle false ≈ lorProject false ◇ realOracle`
    by_abstraction (fun k : K => ((), k))
    refine ⟨rfl, fun _ _ => rfl⟩
  · -- Hop 5: `lorProject true ◇ realOracle ≈ indCpaOracle true`
    by_abstraction (fun p : Unit × K => p.2)
    refine ⟨?_, fun _ ⟨_, _⟩ => rfl⟩
    simp [SymEnc.indCpaOracle, SymEnc.realOracle, OracleReduction.apply, lorProjectRed,
      OracleReduction.stateless, Dist.map_bind, Dist.map_pure]

/-- Concrete security bound: `adv(D, IndCpa) ≤ 2 * adv(indCpaRand_to_indCpa_red D, IndCpaRand)`. -/
theorem indCpaRand_to_indCpa_security {K M R C : Type}
    [ComputableSample K] [ComputableSample R] [ComputableSample C]
    (E : SymEnc K M R C) (D : AdversaryComp Op (LoRSpec M C) Bool) :
    unsignedAdvantage evalOp D (E.indCpaOracle false) (E.indCpaOracle true) ≤
    (2 : Rat) * unsignedAdvantage evalOp ((indCpaRand_to_indCpa_red (Op := Op) M C).applyToAdversary D)
      E.realOracle (SymEnc.idealRandOracle M C) := by
  have hs := computationalSoundness_ind (indCpaRand_to_indCpa_proof (evalOp := evalOp) E) D
    (Comp.QueryLe.top _ D)
  let rf : ReductionFamily Op (SymEncSpec M C) (LoRSpec M C) :=
    ReductionFamily.append
      (ReductionFamily.single { red := lorProjectRed M C false, flip := false })
      (ReductionFamily.single { red := lorProjectRed M C true,  flip := true  })
  have hrw : (compileInd (indCpaRand_to_indCpa_proof (evalOp := evalOp) E)).indUnsignedSum evalOp D =
      (reductionFamilyWeightedAdvantage evalOp rf D E.realOracle (SymEnc.idealRandOracle M C)).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, indCpaRand_to_indCpa_proof, compileInd,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.flip, IndAssumptions.single, IndProof.ofObsEq, IndProof.refl,
      IndProof.reductionTop]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
      reductionFamilyWeightedAdvantage_flip, reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true, signedAdvantage_identity_applyToAdversary, rf]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [h0]; congr 1; grind
  have hwin : (compileInd (indCpaRand_to_indCpa_proof (evalOp := evalOp) E)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (indCpaRand_to_indCpa_proof (evalOp := evalOp) E)).statLoss = 0 := by
    dsimp only [indCpaRand_to_indCpa_proof, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndReductionBundle.flip,
      IndProof.ofObsEq, IndProof.refl, IndProof.reductionTop]
    grind
  rw [hrw, hwin, hstat] at hs
  have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp rf (by simp [rf, ReductionFamily.weight]) D
    E.realOracle (SymEnc.idealRandOracle M C)
  rw [habs] at hs
  change unsignedAdvantage evalOp D _ _ ≤ (2 : Rat) * unsignedAdvantage evalOp ((rf.combine _).applyToAdversary D) _ _
  have hwt : (rf.weight : Rat) = 2 := rfl
  rw [hwt] at hs
  grind

end IndCpaRandToIndCpa

end ConstructiveReductions.Examples
