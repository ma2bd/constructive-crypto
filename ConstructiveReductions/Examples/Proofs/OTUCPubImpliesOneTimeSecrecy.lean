import ConstructiveReductions.Examples.Defs.PubEnc

/-!
# Case Study 4: `OTUC-Pub → OneTimeSecrecy`

Hopscotch parity proof (`OTUCPubImpliesOneTimeSecrecy`): proves that if a public-key encryption
scheme `E` has One-Time Uniform Ciphertexts (`OneTimeUniformCiphertextsPub`), then it satisfies
`OneTimeSecrecy` (Left-or-Right 1-message security), compiling to an explicit 2-branch reduction
`otucPub_to_ots_red`.
-/

namespace ConstructiveReductions.Examples

section OtucPubToOts

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Stateless public-key reduction projecting `.inr (m₀, m₁)` to `.inr (if b then m₁ else m₀)`
while forwarding `.inl ()` (`getPK`) unchanged. -/
def pubLorProjectRed (PK M C : Type) (b : Bool) :
    OracleReduction Op (pairSpec Unit PK M (Option C)) (pairSpec Unit PK (M × M) (Option C)) :=
  OracleReduction.stateless Op _ _ fun q =>
    match q with
    | .inl () => ReductionComp.query (Sum.inl ())
    | .inr p  => ReductionComp.query (Sum.inr (if b then p.2 else p.1))

/-- Standalone 0-`Classical.choice` reduction from `OneTimeSecrecy` to `OneTimeUniformCiphertextsPub`. -/
def otucPub_to_ots_red (PK M C : Type) :
    WinReduction Op (pairSpec Unit PK M (Option C)) (pairSpec Unit PK (M × M) (Option C)) Bool Bool :=
  (ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := pubLorProjectRed PK M C false, flip := false })
    (ReductionFamily.single (Op := Op) { red := pubLorProjectRed PK M C true,  flip := true  })).combine
    (by simp [ReductionFamily.weight])

#audit_constructive otucPub_to_ots_red

/-- Game-hopping proof: `OneTimeUniformCiphertextsPub E → OneTimeSecrecy E`. -/
def otucPub_to_ots_proof {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER] [ComputableSample C]
    (E : PubEnc PK SK M KR ER C) :
    IndProof evalOp
      (IndAssumptions.single E.otucPubReal E.otucPubIdeal)
      WinAssumptions.empty .top
      (E.otsOracle false) (E.otsOracle true) := by
  game_hopping [
    E.otsOracle false,
    (pubLorProjectRed (Op := Op) PK M C false).apply evalOp E.otucPubReal,
    (pubLorProjectRed (Op := Op) PK M C false).apply evalOp E.otucPubIdeal,
    (pubLorProjectRed (Op := Op) PK M C true).apply evalOp E.otucPubIdeal,
    (pubLorProjectRed (Op := Op) PK M C true).apply evalOp E.otucPubReal,
    E.otsOracle true
  ]
  · -- Hop 1: `otsOracle false ≈ pubLorProject false ◇ otucPubReal`
    by_abstraction (fun st : PK × Bool => ((), st))
    refine ⟨?_, ?_⟩
    · rfl
    · intro q ⟨pk, used⟩
      cases q with
      | inl u => cases u; rfl
      | inr p => cases used <;> rfl
  · -- Hop 3: `pubLorProject false ◇ otucPubIdeal ≈ pubLorProject true ◇ otucPubIdeal`
    by_abstraction (fun st : Unit × (PK × Bool) => st)
    refine ⟨rfl, ?_⟩
    intro q ⟨u, pk, used⟩
    cases q with
    | inl v => cases v; rfl
    | inr p => cases used <;> rfl
  · -- Hop 5: `pubLorProject true ◇ otucPubReal ≈ otsOracle true`
    by_abstraction (fun p : Unit × (PK × Bool) => p.2)
    refine ⟨?_, ?_⟩
    · simp [PubEnc.otsOracle, PubEnc.otucPubReal, OracleReduction.apply, pubLorProjectRed,
        OracleReduction.stateless, Dist.map_bind]
      rfl
    · intro q ⟨_, pk, used⟩
      cases q with
      | inl u => cases u; rfl
      | inr p => cases used <;> rfl

/-- Concrete security bound: `adv(D, OneTimeSecrecy) ≤ 2 * adv(otucPub_to_ots_red D, OTUC-Pub)`. -/
theorem otucPub_to_ots_security {PK SK M KR ER C : Type}
    [ComputableSample KR] [ComputableSample ER] [ComputableSample C]
    (E : PubEnc PK SK M KR ER C)
    (D : AdversaryComp Op (pairSpec Unit PK (M × M) (Option C)) Bool) :
    unsignedAdvantage evalOp D (E.otsOracle false) (E.otsOracle true) ≤
    (2 : Rat) * unsignedAdvantage evalOp ((otucPub_to_ots_red (Op := Op) PK M C).applyToAdversary D)
      E.otucPubReal E.otucPubIdeal := by
  have hs := computationalSoundness_ind (otucPub_to_ots_proof (evalOp := evalOp) E) D
    (Comp.QueryLe.top _ D)
  let rf : ReductionFamily Op (pairSpec Unit PK M (Option C)) (pairSpec Unit PK (M × M) (Option C)) :=
    ReductionFamily.append
      (ReductionFamily.single { red := pubLorProjectRed PK M C false, flip := false })
      (ReductionFamily.single { red := pubLorProjectRed PK M C true,  flip := true  })
  have hrw : (compileInd (otucPub_to_ots_proof (evalOp := evalOp) E)).indUnsignedSum evalOp D =
      (reductionFamilyWeightedAdvantage evalOp rf D E.otucPubReal E.otucPubIdeal).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, otucPub_to_ots_proof, compileInd,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.flip, IndAssumptions.single, IndProof.ofObsEq, IndProof.refl,
      IndProof.reductionTop]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
      reductionFamilyWeightedAdvantage_flip, reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true, signedAdvantage_identity_applyToAdversary, rf]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [h0]; congr 1; grind
  have hwin : (compileInd (otucPub_to_ots_proof (evalOp := evalOp) E)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (otucPub_to_ots_proof (evalOp := evalOp) E)).statLoss = 0 := by
    dsimp only [otucPub_to_ots_proof, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndReductionBundle.flip,
      IndProof.ofObsEq, IndProof.refl, IndProof.reductionTop]
    grind
  rw [hrw, hwin, hstat] at hs
  have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp rf (by simp [rf, ReductionFamily.weight]) D
    E.otucPubReal E.otucPubIdeal
  rw [habs] at hs
  change unsignedAdvantage evalOp D _ _ ≤ (2 : Rat) * unsignedAdvantage evalOp ((rf.combine _).applyToAdversary D) _ _
  have hwt : (rf.weight : Rat) = 2 := rfl
  rw [hwt] at hs
  grind

end OtucPubToOts

end ConstructiveReductions.Examples
