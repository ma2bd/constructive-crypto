import ConstructiveReductions.Examples.Defs.PubEnc

/-!
# Case Study 5: ElGamal `OTUC-Pub` from `DDH`

Hopscotch parity proof (`DDHImpliesElGamalOTUCPub`): proves that ElGamal public-key encryption
over any computable `FiniteCyclicGroup G` achieves One-Time Uniform Ciphertexts
(`OneTimeUniformCiphertextsPub`) assuming `DecisionalDH G`.

Demonstrates `by_rand_abstraction` (lazy vs eager randomness) and group bijection invariance
(`FiniteCyclicGroup.uniformDist_mul_left`), compiling to a standalone 0-`Classical.choice`
DDH distinguisher `ddh_elGamal_otuc_red` with weight 1 (exact advantage preservation).
-/

namespace ConstructiveReductions.Examples

section DdhElGamalOtuc

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Explicit computable reduction from ElGamal `OTUC-Pub` to `DecisionalDH G`:
- On `.inl ()` (`getPK`): queries DDH for `(g^a, g^b, g^z)` and returns `g^a`.
- On `.inr m` (`enc`): on the first query, queries DDH for `(g^a, g^b, g^z)` and returns
  `some (g^b, m * g^z)`; on subsequent queries, returns `none`. -/
def ddhToElGamalRed (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (DDHSpec G) (pairSpec Unit G G (Option (G × G))) where
  stateType := Bool
  initialState := Comp.pure false
  queries q :=
    match q with
    | .inl () => (ReductionComp.query ()).bind fun t => Comp.pure t.1
    | .inr m  =>
      ReductionComp.get.bind fun used =>
      if used then Comp.pure none
      else
        (ReductionComp.set true).bind fun _ =>
        (ReductionComp.query ()).bind fun t =>
        Comp.pure (some (t.2.1, grp.mul m t.2.2))

/-- Standalone 0-`Classical.choice` DDH distinguisher extracted from the ElGamal OTUC-Pub proof. -/
def ddh_elGamal_otuc_red (G : Type) [FiniteCyclicGroup G] :
    WinReduction Op (DDHSpec G) (pairSpec Unit G G (Option (G × G))) Bool Bool :=
  WinReduction.ofOriented { red := ddhToElGamalRed G, flip := false }

#audit_constructive ddh_elGamal_otuc_red

/-- Intermediate eager-real ElGamal oracle: pre-samples `(g^a, some (g^b, g^(a*b)))` at setup
and clears the pair to `none` after answering the first encryption query. -/
private def elGamalEagerReal (G : Type) [grp : FiniteCyclicGroup G] :
    OracleImpl (pairSpec Unit G G (Option (G × G))) where
  stateType := G × Option (G × G)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).map fun b =>
      (grp.pow grp.gen a.val, some (grp.pow grp.gen b.val, grp.pow grp.gen (a.val * b.val)))
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr m  =>
      match st.2 with
      | none => Dist.pure (none, st)
      | some (gb, gz) => Dist.pure (some (gb, grp.mul m gz), (st.1, none))

/-- Intermediate eager-ideal ElGamal oracle: pre-samples `(g^a, some (g^b, g^c))` at setup
and clears the pair to `none` after answering the first encryption query. -/
private def elGamalEagerIdeal (G : Type) [grp : FiniteCyclicGroup G] :
    OracleImpl (pairSpec Unit G G (Option (G × G))) where
  stateType := G × Option (G × G)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
    (Dist.uniformFin grp.order grp.order_pos).map fun c =>
      (grp.pow grp.gen a.val, some (grp.pow grp.gen b.val, grp.pow grp.gen c.val))
  queries q st :=
    match q with
    | .inl () => Dist.pure (st.1, st)
    | .inr m  =>
      match st.2 with
      | none => Dist.pure (none, st)
      | some (gb, gz) => Dist.pure (some (gb, grp.mul m gz), (st.1, none))

/-- Game-hopping proof: `DecisionalDH G → OneTimeUniformCiphertextsPub (elGamal G)`. -/
def ddh_elGamal_otuc_proof (G : Type) [grp : FiniteCyclicGroup G] :
    IndProof evalOp
      (IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G))
      WinAssumptions.empty .top
      (elGamal G).otucPubReal (elGamal G).otucPubIdeal := by
  game_hopping [
    (elGamal G).otucPubReal,
    elGamalEagerReal G,
    (ddhToElGamalRed (Op := Op) G).apply evalOp (ddhRealOracle G),
    (ddhToElGamalRed (Op := Op) G).apply evalOp (ddhIdealOracle G),
    elGamalEagerIdeal G,
    (elGamal G).otucPubIdeal
  ]
  · -- Hop 1: `otucPubReal ≈ elGamalEagerReal` via randomized lazy→eager abstraction
    by_rand_abstraction (fun st : G × Bool =>
      if st.2 then Dist.pure (st.1, none)
      else (Dist.uniformFin grp.order grp.order_pos).map fun b =>
        (st.1, some (grp.pow grp.gen b.val, grp.pow st.1 b.val)))
    refine ⟨?_, ?_⟩
    · simp only [PubEnc.otucPubReal, elGamal, elGamalEagerReal, FiniteCyclicGroup.uniformDist_scalar,
        Dist.bind_map, Bool.false_eq_true, ↓reduceIte]
      apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
      funext a
      apply congrArg (Dist.map · (Dist.uniformFin grp.order grp.order_pos))
      funext b
      rw [grp.pow_mul]
    · intro q ⟨pk, used⟩
      cases q with
      | inl u =>
        cases u
        cases used with
        | true => rfl
        | false =>
          simp only [PubEnc.otucPubReal, elGamalEagerReal, Bool.false_eq_true, ↓reduceIte,
            Dist.pure_bind]
          rfl
      | inr m =>
        cases used with
        | true => rfl
        | false =>
          simp only [PubEnc.otucPubReal, elGamal, elGamalEagerReal, FiniteCyclicGroup.uniformDist_scalar,
            Bool.false_eq_true, ↓reduceIte, Dist.bind_map]
          rfl
  · -- Hop 2: `elGamalEagerReal ≈ ddhToElGamalRed ◇ ddhRealOracle` (deterministic projection ←)
    by_abstraction ← (fun st : Bool × (G × G × G) =>
      (st.2.1, if st.1 then none else some (st.2.2.1, st.2.2.2)))
    refine ⟨?_, ?_⟩
    · simp only [OracleReduction.apply, ddhToElGamalRed, ddhRealOracle, elGamalEagerReal,
        Dist.map_bind]
      rfl
    · intro q ⟨used, ga, gb, gz⟩
      cases q with
      | inl u =>
        cases u
        simp only [OracleReduction.apply, ddhToElGamalRed, ddhRealOracle, elGamalEagerReal,
          evalReduction_bind, evalReduction_query, Dist.pure_bind, Dist.map_pure]
        rfl
      | inr m =>
        cases used <;>
          (simp only [OracleReduction.apply, ddhToElGamalRed, ddhRealOracle, elGamalEagerReal,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
            Bool.false_eq_true, ↓reduceIte, Dist.pure_bind, Dist.map_pure]; rfl)
  · -- Hop 4: `ddhToElGamalRed ◇ ddhIdealOracle ≈ elGamalEagerIdeal` (exact same projection!)
    by_abstraction (fun st : Bool × (G × G × G) =>
      (st.2.1, if st.1 then none else some (st.2.2.1, st.2.2.2)))
    refine ⟨?_, ?_⟩
    · simp only [OracleReduction.apply, ddhToElGamalRed, ddhIdealOracle, elGamalEagerIdeal,
        Dist.map_bind]
      rfl
    · intro q ⟨used, ga, gb, gz⟩
      cases q with
      | inl u =>
        cases u
        simp only [OracleReduction.apply, ddhToElGamalRed, ddhIdealOracle, elGamalEagerIdeal,
          evalReduction_bind, evalReduction_query, Dist.pure_bind, Dist.map_pure]
        rfl
      | inr m =>
        cases used <;>
          (simp only [OracleReduction.apply, ddhToElGamalRed, ddhIdealOracle, elGamalEagerIdeal,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
            Bool.false_eq_true, ↓reduceIte, Dist.pure_bind, Dist.map_pure]; rfl)
  · -- Hop 5: `elGamalEagerIdeal ≈ otucPubIdeal` via randomized abstraction ← + group bijection!
    by_rand_abstraction ← (fun st : G × Bool =>
      if st.2 then Dist.pure (st.1, none)
      else (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
           (Dist.uniformFin grp.order grp.order_pos).map fun c =>
             (st.1, some (grp.pow grp.gen b.val, grp.pow grp.gen c.val)))
    refine ⟨?_, ?_⟩
    · simp only [PubEnc.otucPubIdeal, elGamal, elGamalEagerIdeal, FiniteCyclicGroup.uniformDist_scalar,
        Dist.bind_map, Bool.false_eq_true, ↓reduceIte]
    · intro q ⟨pk, used⟩
      cases q with
      | inl u =>
        cases u
        cases used with
        | true => rfl
        | false =>
          simp only [PubEnc.otucPubIdeal, elGamalEagerIdeal, Bool.false_eq_true, ↓reduceIte,
            Dist.pure_bind]
          rfl
      | inr m =>
        cases used with
        | true => rfl
        | false =>
          simp only [PubEnc.otucPubIdeal, elGamalEagerIdeal, Bool.false_eq_true, ↓reduceIte,
            Dist.map_bind, ComputableSample.uniformDist_prod]
          have h1 : (ComputableSample.uniformDist G).bind (fun gb =>
                (ComputableSample.uniformDist G).map fun gz => (some (gb, gz), (pk, (none : Option (G × G))))) =
              (ComputableSample.uniformDist G).bind (fun gb =>
                ((ComputableSample.uniformDist G).map (fun gz => grp.mul m gz)).map fun gz =>
                  (some (gb, gz), (pk, (none : Option (G × G))))) := by
            rw [FiniteCyclicGroup.uniformDist_mul_left m]
          change ((ComputableSample.uniformDist G).bind fun gb =>
                (ComputableSample.uniformDist G).map fun gz => (some (gb, gz), (pk, (none : Option (G × G))))) = _
          rw [h1]
          simp only [FiniteCyclicGroup.uniformFin_map_pow_gen.symm, Dist.bind_map, Dist.map_map]
          rfl

/-- Concrete exact security theorem: for every distinguisher `D`,
`adv(D, ElGamal OTUC-Pub) ≤ adv(ddh_elGamal_otuc_red D, DDH)`. -/
theorem ddh_elGamal_otuc_security (G : Type) [FiniteCyclicGroup G]
    (D : AdversaryComp Op (pairSpec Unit G G (Option (G × G))) Bool) :
    unsignedAdvantage evalOp D (elGamal G).otucPubReal (elGamal G).otucPubIdeal ≤
    unsignedAdvantage evalOp ((ddh_elGamal_otuc_red (Op := Op) G).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) := by
  have hs := computationalSoundness_ind (ddh_elGamal_otuc_proof (evalOp := evalOp) G) D
    (Comp.QueryLe.top _ D)
  have hrw : (compileInd (ddh_elGamal_otuc_proof (evalOp := evalOp) G)).indUnsignedSum evalOp D =
      unsignedAdvantage evalOp ((ddh_elGamal_otuc_red (Op := Op) G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
    dsimp only [IndReductionBundle.indUnsignedSum, ddh_elGamal_otuc_proof, compileInd,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndAssumptions.single, IndProof.ofObsEq, IndProof.reductionTop, ddh_elGamal_otuc_red]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
      reductionFamilyWeightedAdvantage_single, OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary, winReduction_ofOriented_applyToAdversary]
    unfold unsignedAdvantage
    rw [signedAdvantage_oriented_false]
    have h0 : ∀ x : Rat, (0 + (0 + (x + (0 + 0)))).abs + 0 = x.abs := fun x => by grind
    exact h0 _
  have hwin : (compileInd (ddh_elGamal_otuc_proof (evalOp := evalOp) G)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (ddh_elGamal_otuc_proof (evalOp := evalOp) G)).statLoss = 0 := by
    dsimp only [ddh_elGamal_otuc_proof, compileInd, IndReductionBundle.append,
      IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndProof.ofObsEq, IndProof.reductionTop]
    grind
  rw [hrw, hwin, hstat] at hs
  grind

end DdhElGamalOtuc

end ConstructiveReductions.Examples
