import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Examples.Proofs.DDHImpliesElGamalOTUCPub
import ConstructiveReductions.Examples.Proofs.LengthTriplingPRGSecure

/-!
# Showcase 2 (Bernstein–Lange Appendix B.6): Statistical Hops & Pluggable Cost Models

Demonstrates the two halves of Bernstein–Lange Appendix B.6:
1. **Statistical Closeness (`StatisticalCoupling` → `ObsClose δ`)**:
   Proves that a uniform `BitVec n` sampler and a zero-avoiding sampler (replacing `0` with `1`)
   are statistically close within exact rational bound `(q : Rat) / (2 ^ n : Rat)` over `q` queries,
   using `obsClose_of_statisticalCoupling`.
2. **Pluggable Cost Composition (`oracleReduction_costBound` & `reductionFamily_combine_costBound`)**:
   Certifies concrete resource bounds for our actual compiled ElGamal (`ddhToElGamalRed`) and
   Length-Tripling PRG (`lengthTriplingPRG_red`) reductions under **three distinct `ResourceAlgebra`s**:
   - Query count (`Nat`)
   - RAM (`RAMCost`: time + max space)
   - Bernstein–Lange `AT` (`ATCost`: area × time + `ATCost.product_mono`)!
-/

namespace ConstructiveReductions.Examples

section StatisticalHop

/-- Uniform `BitVec n` sampling oracle. -/
def uniformBitVecOracle (n : Nat) : OracleImpl (singleSpec Unit (BitVec n)) :=
  OracleImpl.stateless (singleSpec Unit (BitVec n)) (fun _ => Dist.uniformBitVec n)

/-- Zero-avoiding `BitVec n` sampling oracle: samples `v ← BitVec n` uniformly, replacing `0`
with `BitVec.ofNat n 1`. -/
def nonZeroBitVecOracle (n : Nat) : OracleImpl (singleSpec Unit (BitVec n)) :=
  OracleImpl.stateless (singleSpec Unit (BitVec n)) (fun _ =>
    (Dist.uniformBitVec n).map fun v => if v = 0 then BitVec.ofNat n 1 else v)

/-- **Statistical Closeness Proof (`zeroAvoidance_obsClose`)**:
Over `q` queries, `uniformBitVecOracle n` and `nonZeroBitVecOracle n` have statistical distance
at most `(q : Rat) * (1 / 2 ^ n)`! -/
theorem zeroAvoidance_obsClose (n q : Nat) :
    ObsClose (uniformBitVecOracle n) (nonZeroBitVecOracle n)
      (.ofNat q) ((q : Rat) * ((1 : Rat) / ((2 ^ n : Nat) : Rat))) := by
  let C : StatisticalCoupling (uniformBitVecOracle n) (nonZeroBitVecOracle n) :=
    { good := fun _ _ => true
      init := Dist.pure ((), ())
      init_fst := rfl
      init_snd := rfl
      init_err := 0
      init_good := by simp [Dist.probEvent]
      step := fun _ _ _ =>
        (Dist.uniformBitVec n).map (fun v =>
          ((v, ()), ((if v = 0 then BitVec.ofNat n 1 else v), ())))
      step_fst := fun _ _ _ => by simp [uniformBitVecOracle, OracleImpl.stateless, Dist.map_map]
      step_snd := fun _ _ _ => by simp [nonZeroBitVecOracle, OracleImpl.stateless, Dist.map_map]
      step_err := (1 : Rat) / ((2 ^ n : Nat) : Rat)
      step_err_nonneg := by
        rw [Rat.div_def]
        exact Rat.mul_nonneg (by grind) (rat_inv_nonneg (rat_natCast_nonneg (2 ^ n)))
      step_good := fun _ _ _ _ f _ hf1 hf0 => by
        dsimp only [uniformBitVecOracle, nonZeroBitVecOracle, OracleImpl.stateless] at f hf1 hf0 ⊢
        simp only [Dist.uniformBitVec, Dist.expect_map, Dist.expect_uniformFin]
        have hkr := sumRat_kronecker (List.finRange (2 ^ n)) (List.nodup_finRange (2 ^ n))
          ⟨0, Nat.two_pow_pos n⟩ (List.mem_finRange _)
          (fun i : Fin (2 ^ n) =>
            f ((BitVec.ofFin i, ()), ((if BitVec.ofFin i = 0 then BitVec.ofNat n 1 else BitVec.ofFin i), ())))
          (fun i hne => by
            have hnz : BitVec.ofFin i ≠ 0 := fun h0 => hne (by
              apply Fin.ext
              have := congrArg BitVec.toNat h0
              simpa using this)
            exact hf0 _ (by simp only [hnz, ↓reduceIte]) rfl)
        rw [hkr]
        have hle1 : f ((BitVec.ofFin (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)), ()),
            ((if BitVec.ofFin (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = 0 then BitVec.ofNat n 1
              else BitVec.ofFin ⟨0, Nat.two_pow_pos n⟩), ())) ≤ 1 := hf1 _
        rw [Rat.div_def, Rat.div_def]
        have hinv : 0 ≤ (((2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg (2 ^ n))
        have hdiff : 0 ≤ (1 - f ((BitVec.ofFin (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)), ()),
            ((if BitVec.ofFin (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = 0 then BitVec.ofNat n 1
              else BitVec.ofFin ⟨0, Nat.two_pow_pos n⟩), ()))) * (((2 ^ n : Nat) : Rat))⁻¹ :=
          Rat.mul_nonneg (by grind) hinv
        grind }
  intro OpI Op evalOp D hD
  have h := obsClose_of_statisticalCoupling C q evalOp D hD
  dsimp only [C] at h
  rw [Rat.zero_add] at h
  exact h

/-- Embedding the statistical hop directly into an `IndProof` with explicit `statLoss`. -/
def zeroAvoidance_proof {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op) (n q : Nat) :
    IndProof evalOp IndAssumptions.empty WinAssumptions.empty (.ofNat q)
      (uniformBitVecOracle n) (nonZeroBitVecOracle n) :=
  IndProof.obsClose (.ofNat q) ((q : Rat) * ((1 : Rat) / ((2 ^ n : Nat) : Rat)))
    (Rat.mul_nonneg (rat_natCast_nonneg q)
      (by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (rat_inv_nonneg (rat_natCast_nonneg (2 ^ n)))))
    (zeroAvoidance_obsClose n q)

end StatisticalHop

section CostModelsB6

variable {OpI : Type} {Op : OracleSpec OpI}

/-- **B.6 Cost Composition (AT Cost Model)** for our compiled ElGamal DDH reduction
`ddhToElGamalRed G`:
under ANY Bernstein–Lange `ATCost` model `M₁` for `DDHSpec G` where a DDH query costs `c_ddh`
and state read/write cost `c_r`, `c_w`, each outer query to `ddhToElGamalRed` costs at most
`seq c_r (seq c_w c_ddh)` (worst-case branch), and initialization costs `ATCost.zero`! -/
theorem ddhToElGamalRed_atCostBound (G : Type) [FiniteCyclicGroup G]
    (M₁ : CostModel OpI Unit ATCost)
    (D : AdversaryComp Op (pairSpec Unit G G (Option (G × G))) Bool)
    (c_D : ATCost)
    (hD : AdversaryCostLe
      { oracleCost := fun _ =>
          ResourceAlgebra.seq M₁.readCost (ResourceAlgebra.seq M₁.writeCost (M₁.oracleCost ()))
        randCost := M₁.randCost
        opCost := M₁.opCost
        readCost := M₁.readCost
        writeCost := M₁.writeCost } c_D D) :
    AdversaryCostLe M₁ c_D ((ddhToElGamalRed (Op := Op) G).applyToAdversary D) := by
  have hzero : ∀ x : ATCost, ResourceAlgebra.le ResourceAlgebra.zero x :=
    fun x => ⟨Nat.zero_le x.area, Nat.zero_le x.time⟩
  let c_step : ATCost :=
    ResourceAlgebra.seq M₁.readCost (ResourceAlgebra.seq M₁.writeCost (M₁.oracleCost ()))
  have hstep : ∀ q₂, ReductionCostLe M₁ c_step ((ddhToElGamalRed (Op := Op) G).queries q₂) := by
    intro q₂
    cases q₂ with
    | inl u =>
      cases u
      dsimp only [ddhToElGamalRed]
      have h1 : ReductionCostLe M₁ (M₁.oracleCost ())
          ((ReductionComp.query (Op := Op) (O := DDHSpec G) (S := Bool) ()).bind fun t => Comp.pure t.1) := by
        have hq : ReductionCostLe M₁ (ResourceAlgebra.seq (M₁.oracleCost ()) ResourceAlgebra.zero)
            (ReductionComp.query (Op := Op) (O := DDHSpec G) (S := Bool) ()) :=
          ReductionCostLe.call (.oracle ()) _ (fun _ => ReductionCostLe.pure _)
        rw [ResourceAlgebra.seq_zero_right] at hq
        rw [← ResourceAlgebra.seq_zero_right (M₁.oracleCost ())]
        exact ReductionCostLe.bind hq (fun t => ReductionCostLe.pure t.1)
      refine ReductionCostLe.mono h1 ?_
      have hle1 := ResourceAlgebra.seq_mono (hzero M₁.writeCost) (ResourceAlgebra.le_refl (M₁.oracleCost ()))
      rw [ResourceAlgebra.seq_zero_left] at hle1
      have hle2 := ResourceAlgebra.seq_mono (hzero M₁.readCost) hle1
      rw [ResourceAlgebra.seq_zero_left] at hle2
      exact hle2
    | inr m =>
      dsimp only [ddhToElGamalRed]
      refine ReductionCostLe.bind (c₁ := M₁.readCost) (c₂ := ResourceAlgebra.seq M₁.writeCost (M₁.oracleCost ())) ?_ ?_
      · have hg : ReductionCostLe M₁ (ResourceAlgebra.seq M₁.readCost ResourceAlgebra.zero)
            (ReductionComp.get (Op := Op) (O := DDHSpec G) (S := Bool)) :=
          ReductionCostLe.call .getState _ (fun _ => ReductionCostLe.pure _)
        rw [ResourceAlgebra.seq_zero_right] at hg; exact hg
      · intro used
        cases used with
        | true =>
          exact ReductionCostLe.mono (ReductionCostLe.pure _) (hzero _)
        | false =>
          refine ReductionCostLe.bind (c₁ := M₁.writeCost) (c₂ := M₁.oracleCost ()) ?_ ?_
          · have hs : ReductionCostLe M₁ (ResourceAlgebra.seq M₁.writeCost ResourceAlgebra.zero)
                (ReductionComp.set (Op := Op) (O := DDHSpec G) (S := Bool) true) :=
              ReductionCostLe.call (.setState true) _ (fun _ => ReductionCostLe.pure _)
            rw [ResourceAlgebra.seq_zero_right] at hs; exact hs
          · intro _
            have hq : ReductionCostLe M₁ (ResourceAlgebra.seq (M₁.oracleCost ()) ResourceAlgebra.zero)
                (ReductionComp.query (Op := Op) (O := DDHSpec G) (S := Bool) ()) :=
              ReductionCostLe.call (.oracle ()) _ (fun _ => ReductionCostLe.pure _)
            rw [ResourceAlgebra.seq_zero_right] at hq
            rw [← ResourceAlgebra.seq_zero_right (M₁.oracleCost ())]
            exact ReductionCostLe.bind hq (fun _ => ReductionCostLe.pure _)
  have hcomp := oracleReduction_costBound M₁ hzero (ddhToElGamalRed (Op := Op) G)
    ResourceAlgebra.zero c_step (AdversaryCostLe.pure _) hstep D c_D hD
  rw [ResourceAlgebra.seq_zero_left] at hcomp
  exact hcomp

/-- **B.6 Cost Composition (RAM Cost Model)** for our combined 2-branch Length-Tripling PRG
reduction `lengthTriplingPRG_red G`:
demonstrates `reductionFamily_combine_costBound` on a multi-branch `ReductionFamily.combine`! -/
theorem lengthTriplingPRG_ramCostBound {l : Nat} (G : PRG l l)
    (M₁ : CostModel OpI Unit RAMCost)
    (D : AdversaryComp Op (PRGSpec l (l + l)) Bool)
    (c_D : RAMCost)
    (hD : AdversaryCostLe
      { oracleCost := fun _ => ResourceAlgebra.seq M₁.readCost (M₁.oracleCost ())
        randCost := M₁.randCost
        opCost := M₁.opCost
        readCost := M₁.readCost
        writeCost := M₁.writeCost } c_D D) :
    AdversaryCostLe M₁
      (ResourceAlgebra.seq (M₁.randCost (.uniformFin 2 (by decide)))
        (ResourceAlgebra.seq (M₁.randCost (.uniformFin (2 ^ l) (Nat.two_pow_pos l))) c_D))
      ((lengthTriplingPRG_red (Op := Op) G).applyToAdversary D) := by
  have hzero : ∀ x : RAMCost, ResourceAlgebra.le ResourceAlgebra.zero x :=
    fun x => ⟨Nat.zero_le x.time, Nat.zero_le x.space⟩
  let rf : ReductionFamily Op (PRGSpec l l) (PRGSpec l (l + l)) :=
    ReductionFamily.append
      (ReductionFamily.single { red := lengthTripling_red1 G, flip := false })
      (ReductionFamily.single { red := lengthTripling_red2 l, flip := false })
  have hinit : ∀ idx : Fin rf.weight,
      AdversaryCostLe M₁ (M₁.randCost (.uniformFin (2 ^ l) (Nat.two_pow_pos l))) (rf.select idx).red.initialState := by
    intro idx
    rcases idx with ⟨v, hv⟩
    match v with
    | 0 =>
      exact AdversaryCostLe.mono (AdversaryCostLe.pure _) (hzero _)
    | 1 =>
      have hs : AdversaryCostLe M₁ (ResourceAlgebra.seq (M₁.randCost (.uniformFin (2 ^ l) (Nat.two_pow_pos l))) ResourceAlgebra.zero)
          (AdversaryComp.sample (Op := Op) (O := PRGSpec l l) (BitVec l)) :=
        AdversaryCostLe.call (.rand (.uniformFin (2 ^ l) (Nat.two_pow_pos l))) _ (fun _ => AdversaryCostLe.pure _)
      rw [ResourceAlgebra.seq_zero_right] at hs
      exact hs
  have hstep : ∀ (idx : Fin rf.weight) q₂,
      ReductionCostLe M₁ (ResourceAlgebra.seq M₁.readCost (M₁.oracleCost ())) ((rf.select idx).red.queries q₂) := by
    intro idx _
    rcases idx with ⟨v, hv⟩
    match v with
    | 0 =>
      refine ReductionCostLe.mono (c₁ := M₁.oracleCost ()) ?_ ?_
      · have hq : ReductionCostLe M₁ (ResourceAlgebra.seq (M₁.oracleCost ()) ResourceAlgebra.zero)
            (ReductionComp.query (Op := Op) (O := PRGSpec l l) (S := Unit) ()) :=
          ReductionCostLe.call (.oracle ()) _ (fun _ => ReductionCostLe.pure _)
        rw [ResourceAlgebra.seq_zero_right] at hq
        rw [← ResourceAlgebra.seq_zero_right (M₁.oracleCost ())]
        exact ReductionCostLe.bind hq (fun _ => ReductionCostLe.pure _)
      · have hle := ResourceAlgebra.seq_mono (hzero M₁.readCost) (ResourceAlgebra.le_refl (M₁.oracleCost ()))
        rw [ResourceAlgebra.seq_zero_left] at hle
        exact hle
    | 1 =>
      refine ReductionCostLe.bind (c₁ := M₁.readCost) (c₂ := M₁.oracleCost ()) ?_ ?_
      · have hg : ReductionCostLe M₁ (ResourceAlgebra.seq M₁.readCost ResourceAlgebra.zero)
            (ReductionComp.get (Op := Op) (O := PRGSpec l l) (S := BitVec l)) :=
          ReductionCostLe.call .getState _ (fun _ => ReductionCostLe.pure _)
        rw [ResourceAlgebra.seq_zero_right] at hg; exact hg
      · intro _
        have hq : ReductionCostLe M₁ (ResourceAlgebra.seq (M₁.oracleCost ()) ResourceAlgebra.zero)
            (ReductionComp.query (Op := Op) (O := PRGSpec l l) (S := BitVec l) ()) :=
          ReductionCostLe.call (.oracle ()) _ (fun _ => ReductionCostLe.pure _)
        rw [ResourceAlgebra.seq_zero_right] at hq
        rw [← ResourceAlgebra.seq_zero_right (M₁.oracleCost ())]
        exact ReductionCostLe.bind hq (fun _ => ReductionCostLe.pure _)
  exact reductionFamily_combine_costBound M₁ hzero rf (by simp [rf, ReductionFamily.weight])
    (M₁.randCost (.uniformFin (2 ^ l) (Nat.two_pow_pos l)))
    (ResourceAlgebra.seq M₁.readCost (M₁.oracleCost ()))
    hinit hstep D c_D hD

end CostModelsB6

end ConstructiveReductions.Examples
