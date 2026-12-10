import ConstructiveReductions.Examples.Defs.PRG

/-!
# Case Study 1: Length-Tripling PRG from Length-Doubling PRG

Hopscotch parity proof (`LengthTriplingPRGSecure`): proves that if `G : PRG l l` is a
length-doubling PRG, then `lengthTriplingPRG G : PRG l (l + l)` is a secure PRG,
compiling to an explicit 2-branch computable PRG distinguisher `lengthTriplingPRG_red`
with exact advantage identity `adv(D, G₃) = 2 * adv(R(D), G)`.
-/

namespace ConstructiveReductions.Examples

section LengthTripling

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- First reduction `R₁`: queries inner PRG for `(a, b) : BitVec (l + l)`, applies `G` to `b`
to get `(c, d)`, and returns `a ++ c ++ d`. -/
def lengthTripling_red1 {l : Nat} (G : PRG l l) :
    OracleReduction Op (PRGSpec l l) (PRGSpec l (l + l)) :=
  OracleReduction.stateless Op (PRGSpec l l) (PRGSpec l (l + l)) fun _ =>
    (ReductionComp.query ()).bind fun ab =>
      let (a, b) := bitVecSplit ab
      let (c, d) := bitVecSplit (G.eval b)
      Comp.pure ((a ++ (c ++ d)).cast (by omega))

/-- Second reduction `R₂`: samples a fresh `a : BitVec l` at setup, queries inner PRG for
`(c, d) : BitVec (l + l)`, and returns `a ++ c ++ d`. -/
def lengthTripling_red2 (l : Nat) :
    OracleReduction Op (PRGSpec l l) (PRGSpec l (l + l)) where
  stateType := BitVec l
  initialState := AdversaryComp.sample (BitVec l)
  queries _ :=
    ReductionComp.get.bind fun a =>
    (ReductionComp.query ()).bind fun cd =>
      let (c, d) := bitVecSplit cd
      Comp.pure ((a ++ (c ++ d)).cast (by omega))

/-- Standalone 0-`Classical.choice` compiled attack against `G` extracted from the
length-tripling PRG proof (uniformly picks between `R₁` and `R₂`). -/
def lengthTriplingPRG_red {l : Nat} (G : PRG l l) :
    WinReduction Op (PRGSpec l l) (PRGSpec l (l + l)) Bool Bool :=
  (ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := lengthTripling_red1 G, flip := false })
    (ReductionFamily.single (Op := Op) { red := lengthTripling_red2 l, flip := false })).combine
    (by simp [ReductionFamily.weight])

#audit_constructive lengthTriplingPRG_red

/-- Game-hopping proof that `lengthTriplingPRG G` is a secure PRG assuming `SecurePRG G`. -/
def lengthTriplingPRG_proof {l : Nat} (G : PRG l l) :
    IndProof evalOp (SecurePRGAssumptions G) WinAssumptions.empty .top
      (lengthTriplingPRG G).realOracle (PRG.idealOracle l (l + l)) := by
  game_hopping [
    (lengthTriplingPRG G).realOracle,
    (lengthTripling_red1 (Op := Op) G).apply evalOp G.realOracle,
    (lengthTripling_red1 (Op := Op) G).apply evalOp (PRG.idealOracle l l),
    (lengthTripling_red2 (Op := Op) l).apply evalOp G.realOracle,
    (lengthTripling_red2 (Op := Op) l).apply evalOp (PRG.idealOracle l l),
    PRG.idealOracle l (l + l)
  ]
  · -- Hop 1: `G₃.realOracle ≈ R₁ ◇ G.realOracle`
    by_abstraction (fun seed : BitVec l => ((), seed))
    refine ⟨?_, ?_⟩
    · rfl
    · intro _ seed
      simp [PRG.realOracle, lengthTriplingPRG, OracleReduction.apply, lengthTripling_red1,
        OracleReduction.stateless, evalReduction_bind]
      rfl
  · -- Hop 3: `R₁ ◇ G.idealOracle ≈ R₂ ◇ G.realOracle`
    by_abstraction (fun p : Unit × BitVec (l + l) => bitVecSplit p.2)
    refine ⟨?_, ?_⟩
    · simp only [OracleReduction.apply, lengthTripling_red1, lengthTripling_red2, OracleReduction.stateless,
        PRG.idealOracle, PRG.realOracle, OracleReduction.evalAdversaryState, evalAdversaryState_sample,
        ComputableSample.uniformDist_bitVec, Dist.map_bind, Dist.map_pure]
      change (Dist.uniformBitVec (l + l)).map bitVecSplit = _
      rw [uniformBitVec_map_split l l, dist_bind_map_comm]
    · intro _ ⟨_, ab⟩
      simp [OracleReduction.apply, lengthTripling_red1, lengthTripling_red2, OracleReduction.stateless,
        PRG.idealOracle, PRG.realOracle, evalReduction_bind]
  · -- Hop 5: `R₂ ◇ G.idealOracle ≈ idealOracle l (l + l)`
    by_abstraction (fun p : BitVec l × BitVec (l + l) =>
      let (c, d) := bitVecSplit p.2
      (p.1 ++ (c ++ d)).cast (by omega))
    refine ⟨?_, ?_⟩
    · simp only [OracleReduction.apply, lengthTripling_red2, PRG.idealOracle,
        evalAdversaryState_sample, ComputableSample.uniformDist_bitVec, Dist.map_bind, Dist.map_map]
      have hcast : ∀ (a : BitVec l) (cd : BitVec (l + l)),
          (a ++ ((bitVecSplit cd).1 ++ (bitVecSplit cd).2)).cast (by omega : l + (l + l) = l + (l + l)) =
          a ++ cd := fun a cd => by
        rw [bitVecAppend_split cd]; rfl
      have hfn : (fun x : BitVec (l + l) => (Dist.uniformBitVec l).map fun a =>
            (a ++ ((bitVecSplit x).1 ++ (bitVecSplit x).2)).cast (by omega : l + (l + l) = l + (l + l))) =
          (fun x : BitVec (l + l) => (Dist.uniformBitVec l).map fun a => a ++ x) := by
        funext x; apply congrArg (Dist.map · (Dist.uniformBitVec l)); funext a; exact hcast a x
      change (Dist.uniformBitVec (l + l)).bind (fun x => (Dist.uniformBitVec l).map fun a =>
            (a ++ ((bitVecSplit x).1 ++ (bitVecSplit x).2)).cast (by omega : l + (l + l) = l + (l + l))) = _
      rw [hfn, dist_bind_map_comm]
      exact Dist.uniformBitVec_append l (l + l)
    · intro _ ⟨a, cd⟩
      simp [OracleReduction.apply, lengthTripling_red2, PRG.idealOracle, evalReduction_bind]

/-- Concrete exact security theorem: for every distinguisher `D`, the unsigned advantage against
`lengthTriplingPRG G` is at most `2 * unsignedAdvantage (lengthTriplingPRG_red G |>.applyToAdversary D) G`. -/
theorem lengthTriplingPRG_security {l : Nat} (G : PRG l l)
    (D : AdversaryComp Op (PRGSpec l (l + l)) Bool) :
    unsignedAdvantage evalOp D (lengthTriplingPRG G).realOracle (PRG.idealOracle l (l + l)) ≤
    (2 : Rat) * unsignedAdvantage evalOp ((lengthTriplingPRG_red (Op := Op) G).applyToAdversary D)
      G.realOracle (PRG.idealOracle l l) := by
  have hs := computationalSoundness_ind (lengthTriplingPRG_proof (evalOp := evalOp) G) D
    (Comp.QueryLe.top _ D)
  let rf : ReductionFamily Op (PRGSpec l l) (PRGSpec l (l + l)) :=
    ReductionFamily.append
      (ReductionFamily.single { red := lengthTripling_red1 G, flip := false })
      (ReductionFamily.single { red := lengthTripling_red2 l, flip := false })
  have hrw : (compileInd (lengthTriplingPRG_proof (evalOp := evalOp) G)).indUnsignedSum evalOp D =
      (reductionFamilyWeightedAdvantage evalOp rf D G.realOracle (PRG.idealOracle l l)).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, lengthTriplingPRG_proof, compileInd,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      SecurePRGAssumptions, IndAssumptions.single, IndProof.ofObsEq, IndProof.reductionTop]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
      reductionFamilyWeightedAdvantage_single, OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary, rf]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [h0]; congr 1; grind
  have hwin : (compileInd (lengthTriplingPRG_proof (evalOp := evalOp) G)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (lengthTriplingPRG_proof (evalOp := evalOp) G)).statLoss = 0 := by
    dsimp only [lengthTriplingPRG_proof, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndProof.ofObsEq, IndProof.reductionTop]
    grind
  rw [hrw, hwin, hstat] at hs
  have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp rf (by simp [rf, ReductionFamily.weight]) D
    G.realOracle (PRG.idealOracle l l)
  rw [habs] at hs
  change unsignedAdvantage evalOp D _ _ ≤ (2 : Rat) * unsignedAdvantage evalOp ((rf.combine _).applyToAdversary D) _ _
  have hwt : (rf.weight : Rat) = 2 := rfl
  rw [hwt] at hs
  grind

end LengthTripling

end ConstructiveReductions.Examples
