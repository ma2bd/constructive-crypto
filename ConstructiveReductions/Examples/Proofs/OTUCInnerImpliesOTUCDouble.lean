import ConstructiveReductions.Examples.Defs.SymEnc

/-!
# Case Study 2: Double Symmetric Encryption (`OTUCInnerImpliesOTUCDouble`)

Hopscotch parity proof (`OTUCInnerImpliesOTUCDouble`): proves that if the inner symmetric
encryption scheme `E₁` has one-time uniform ciphertexts (`OTUC`), then double encryption
`doubleSymEnc E₁ E₂` also has `OTUC` (actually valid for any `E₂` — here we prove `OTUC E₂`
suffices directly, OR `OTUC E₁` when `E₂` is outer, matching Hopscotch where `E₁` is inner
and `E₂` is outer: wait — if `E₂` has `OTUC`, `E₂(k₂, E₁(k₁, m))` is uniform for ANY `E₁`!).
We prove `OTUC E₂ → OTUC (doubleSymEnc E₁ E₂)` with weight 1 (exact advantage equality!) and
extract the zero-`Classical.choice` reduction `otucDouble_red`.
-/

namespace ConstructiveReductions.Examples

section DoubleSymEnc

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Explicit computable reduction from `OTUC (doubleSymEnc E₁ E₂)` to `OTUC E₂`:
samples inner key `k₁` at setup; on encryption query `m`, samples `r₁`, encrypts `c₁ = E₁.enc k₁ m r₁`,
and forwards `c₁` to the outer `E₂` oracle! -/
def otucDouble_oracleRed {K₁ M R₁ C₁ C₂ : Type}
    [ComputableSample K₁] [ComputableSample R₁]
    (E₁ : SymEnc K₁ M R₁ C₁) :
    OracleReduction Op (SymEncSpec C₁ C₂) (SymEncSpec M C₂) where
  stateType := K₁
  initialState := AdversaryComp.sample K₁
  queries m :=
    ReductionComp.get.bind fun k₁ =>
    (ReductionComp.sample R₁).bind fun r₁ =>
    ReductionComp.query (E₁.enc k₁ m r₁)

/-- Standalone 0-`Classical.choice` reduction program extracted from the double-encryption proof. -/
def otucDouble_red {K₁ M R₁ C₁ C₂ : Type}
    [ComputableSample K₁] [ComputableSample R₁]
    (E₁ : SymEnc K₁ M R₁ C₁) :
    WinReduction Op (SymEncSpec C₁ C₂) (SymEncSpec M C₂) Bool Bool :=
  WinReduction.ofOriented { red := otucDouble_oracleRed E₁, flip := false }

#audit_constructive otucDouble_red

/-- Game-hopping proof: `OTUC E₂ → OTUC (doubleSymEnc E₁ E₂)` (valid for any query bound `q_b`,
including `q_b = 1` for OTUC and `q_b = .top` for IND-CPA-Rand!). -/
def otucDouble_proof {K₁ K₂ M R₁ R₂ C₁ C₂ : Type}
    [ComputableSample K₁] [ComputableSample K₂]
    [ComputableSample R₁] [ComputableSample R₂] [ComputableSample C₂]
    (E₁ : SymEnc K₁ M R₁ C₁) (E₂ : SymEnc K₂ C₁ R₂ C₂) :
    IndProof evalOp (IndAssumptions.single E₂.realOracle (SymEnc.idealRandOracle C₁ C₂))
      WinAssumptions.empty .top
      (doubleSymEnc E₁ E₂).realOracle (SymEnc.idealRandOracle M C₂) := by
  game_hopping [
    (doubleSymEnc E₁ E₂).realOracle,
    (otucDouble_oracleRed (Op := Op) E₁).apply evalOp E₂.realOracle,
    (otucDouble_oracleRed (Op := Op) E₁).apply evalOp (SymEnc.idealRandOracle C₁ C₂),
    SymEnc.idealRandOracle M C₂
  ]
  · -- Hop 1: `(doubleSymEnc E₁ E₂).realOracle ≈ R ◇ E₂.realOracle`
    by_abstraction (fun k : K₁ × K₂ => k)
    refine ⟨?_, ?_⟩
    · simp only [SymEnc.realOracle, OracleReduction.apply, otucDouble_oracleRed,
        evalAdversaryState_sample, ComputableSample.uniformDist_prod, Dist.map_bind, Dist.map_map]
      exact dist_bind_map_comm (ComputableSample.uniformDist K₁) (ComputableSample.uniformDist K₂) Prod.mk
    · intro m ⟨k₁, k₂⟩
      simp only [SymEnc.realOracle, doubleSymEnc, OracleReduction.apply, otucDouble_oracleRed,
        evalReduction_bind, evalReduction_get, evalReduction_sample, evalReduction_query,
        ComputableSample.uniformDist_prod, Dist.map_bind, Dist.pure_bind, Dist.map_map]
      rfl
  · -- Hop 3: `R ◇ idealRandOracle C₁ C₂ ≈ idealRandOracle M C₂`
    by_abstraction (fun _ : K₁ × Unit => ())
    refine ⟨?_, ?_⟩
    · simp only [SymEnc.idealRandOracle, OracleImpl.stateless, OracleReduction.apply,
        otucDouble_oracleRed, evalAdversaryState_sample, Dist.pure_bind, Dist.map_map]
      exact dist_map_const _ ()
    · intro m ⟨k₁, _⟩
      simp only [SymEnc.idealRandOracle, OracleImpl.stateless, OracleReduction.apply,
        otucDouble_oracleRed, evalReduction_bind, evalReduction_get, evalReduction_sample, evalReduction_query,
        Dist.pure_bind, Dist.map_bind, Dist.map_map, mapSecond_apply]
      change (ComputableSample.uniformDist R₁).bind (fun _ =>
        (ComputableSample.uniformDist C₂).map fun c => (c, ())) = _
      rw [Dist.bind_const]

/-- Concrete exact security bound: `adv(D, doubleSymEnc) ≤ adv(otucDouble_red D, E₂)`. -/
theorem otucDouble_security {K₁ K₂ M R₁ R₂ C₁ C₂ : Type}
    [ComputableSample K₁] [ComputableSample K₂]
    [ComputableSample R₁] [ComputableSample R₂] [ComputableSample C₂]
    (E₁ : SymEnc K₁ M R₁ C₁) (E₂ : SymEnc K₂ C₁ R₂ C₂)
    (D : AdversaryComp Op (SymEncSpec M C₂) Bool) :
    unsignedAdvantage evalOp D (doubleSymEnc E₁ E₂).realOracle (SymEnc.idealRandOracle M C₂) ≤
    unsignedAdvantage evalOp ((otucDouble_red (Op := Op) E₁).applyToAdversary D)
      E₂.realOracle (SymEnc.idealRandOracle C₁ C₂) := by
  have hs := computationalSoundness_ind (otucDouble_proof (evalOp := evalOp) E₁ E₂) D
    (Comp.QueryLe.top _ D)
  have hrw : (compileInd (otucDouble_proof (evalOp := evalOp) E₁ E₂)).indUnsignedSum evalOp D =
      unsignedAdvantage evalOp ((otucDouble_red (Op := Op) E₁).applyToAdversary D)
        E₂.realOracle (SymEnc.idealRandOracle C₁ C₂) := by
    dsimp only [IndReductionBundle.indUnsignedSum, otucDouble_proof, compileInd,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndAssumptions.single, IndProof.ofObsEq, IndProof.reductionTop, otucDouble_red]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
      reductionFamilyWeightedAdvantage_single, OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary, winReduction_ofOriented_applyToAdversary]
    unfold unsignedAdvantage
    rw [signedAdvantage_oriented_false]
    have h0 : ∀ x : Rat, (0 + (x + 0)).abs + 0 = x.abs := fun x => by grind
    exact h0 _
  have hwin : (compileInd (otucDouble_proof (evalOp := evalOp) E₁ E₂)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (otucDouble_proof (evalOp := evalOp) E₁ E₂)).statLoss = 0 := by
    dsimp only [otucDouble_proof, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndProof.ofObsEq, IndProof.reductionTop]
    grind
  rw [hrw, hwin, hstat] at hs
  grind

end DoubleSymEnc

end ConstructiveReductions.Examples
