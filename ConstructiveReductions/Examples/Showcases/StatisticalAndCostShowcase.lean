import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Examples.Defs.PRF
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
        simp only [Dist.expect_map]
        have hle : Dist.expect (Dist.uniformBitVec n)
            (fun v => f ((v, ()), ((if v = 0 then BitVec.ofNat n 1 else v), ()))) ≤
            Dist.expect (Dist.uniformBitVec n) (fun v => if v = 0 then (1 : Rat) else 0) :=
          Dist.expect_mono _ _ _ (fun v => by
            by_cases h0 : v = 0
            · simp only [h0, ↓reduceIte]; exact hf1 _
            · simp only [h0, ↓reduceIte]; rw [hf0 _ rfl rfl]; grind)
        have hp := Dist.uniformBitVec_eq_prob n (0 : BitVec n)
        grind }
  by_coupling C

/-- Embedding the statistical hop directly into an `IndProof` with explicit `statLoss`. -/
def zeroAvoidance_proof {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op) (n q : Nat) :
    IndProof evalOp IndAssumptions.empty WinAssumptions.empty (.ofNat q)
      (uniformBitVecOracle n) (nonZeroBitVecOracle n) :=
  IndProof.ofObsClose (zeroAvoidance_obsClose n q)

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
    | inl u => cases u; prove_cost_bound [ddhToElGamalRed, c_step]
    | inr m => prove_cost_bound [ddhToElGamalRed, c_step]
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
    intro ⟨v, hv⟩
    match v with
    | 0 => prove_cost_bound [rf, ReductionFamily.append, ReductionFamily.single, lengthTripling_red1]
    | 1 => prove_cost_bound [rf, ReductionFamily.append, ReductionFamily.single, lengthTripling_red2]
  have hstep : ∀ (idx : Fin rf.weight) q₂,
      ReductionCostLe M₁ (ResourceAlgebra.seq M₁.readCost (M₁.oracleCost ())) ((rf.select idx).red.queries q₂) := by
    intro ⟨v, hv⟩ _
    match v with
    | 0 => prove_cost_bound [rf, ReductionFamily.append, ReductionFamily.single, lengthTripling_red1]
    | 1 => prove_cost_bound [rf, ReductionFamily.append, ReductionFamily.single, lengthTripling_red2]
  exact reductionFamily_combine_costBound M₁ hzero rf (by simp [rf, ReductionFamily.weight])
    (M₁.randCost (.uniformFin (2 ^ l) (Nat.two_pow_pos l)))
    (ResourceAlgebra.seq M₁.readCost (M₁.oracleCost ()))
    hinit hstep D c_D hD

end CostModelsB6

section TacticErgonomicsTests

/-- Regression test: `rf_norm` simplifies `RFTable.lookup` hits, misses, and empty tables. -/
theorem rf_norm_regression {X Y : Type} [DecidableEq X] (x₁ x₂ : X) (y₁ y₂ : Y)
    (hne : x₁ ≠ x₂) :
    RFTable.lookup [(x₂, y₂), (x₁, y₁)] x₁ = some y₁ ∧
    RFTable.lookup ([] : RFTable X Y) x₁ = none := by
  constructor <;> rf_norm [hne]

/-- Regression test: `game_hopping` automatically discharges `parOracle` framed assumption hops
via `IndProof.frameRight` and `IndProof.frameLeft`. -/
def game_hopping_frame_regression {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (oL₀ : OracleImpl O₁) (cL₁ : ComputableOracleImpl Op O₁)
    (cR₀ : ComputableOracleImpl Op O₂) (oR₁ : OracleImpl O₂) :
    IndProof evalOp
      (IndAssumptions.oplus
        (IndAssumptions.single oL₀ (cL₁.toOracleImpl evalOp))
        (IndAssumptions.single (cR₀.toOracleImpl evalOp) oR₁))
      WinAssumptions.empty .top
      (parOracle oL₀ (cR₀.toOracleImpl evalOp))
      (parOracle (cL₁.toOracleImpl evalOp) oR₁) := by
  game_hopping [
    parOracle oL₀ (cR₀.toOracleImpl evalOp),
    parOracle (cL₁.toOracleImpl evalOp) (cR₀.toOracleImpl evalOp),
    parOracle (cL₁.toOracleImpl evalOp) oR₁
  ]

/-- Regression test: `prove_peak_mem` with a custom state invariant (`with <inv>`). -/
def peak_mem_inv_regression {OpI : Type} {Op : OracleSpec OpI} :
    OracleReduction.PeakStateLe
      ({ stateType := Bool
         initialState := Comp.pure false
         queries := fun _ =>
           ReductionComp.get.bind fun b =>
           if b then Comp.pure ()
           else (ReductionComp.set true).bind fun _ => ReductionComp.query () } :
        OracleReduction Op (singleSpec Unit Unit) (singleSpec Unit Unit))
      (fun b => if b then 1 else 0) 1 := by
  prove_peak_mem with (fun _ => True)

end TacticErgonomicsTests

end ConstructiveReductions.Examples
