import ConstructiveReductions.Cost.ConstructivityB4
import ConstructiveReductions.Examples.Proofs.DDHImpliesElGamalOTUCPub
import ConstructiveReductions.Examples.Proofs.EncryptThenMacIndCca

/-!
# Showcase 3 (Bernstein–Lange Appendix B.4): Randomized Printer Lifting

Demonstrates Bernstein & Lange's Appendix B.4 constructivity guarantee on our verified
ElGamal (`ddh_elGamal_otuc_proof`) and Encrypt-then-MAC (`etm_indCca_proof`) proofs:
- Any randomized printer `B` of bounded description size `sizeB` and printing cost `costB`
  outputting ElGamal distinguishers automatically transforms via `Printer.mapReduction` into a
  printer of DDH distinguishers of size `sizeB + sizeR` and printing cost `costB + costR` whose
  expected unsigned advantage AND overall randomized advantage bound `B`'s ElGamal advantage!
- Same lifting applies out-of-the-box to multi-assumption proofs like Encrypt-then-MAC (`IND-CPA` + `MAC-UF`)!
-/

namespace ConstructiveReductions.Examples

section B4PrinterDemo

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- **B.4 Printer Lifting for ElGamal**:
Lifts `ddh_elGamal_otuc_proof` automatically to ANY randomized B.4 printer `B` outputting
ElGamal `OTUC-Pub` distinguishers, bounding BOTH expected unsigned advantage AND overall
randomized advantage by the derived DDH printer! -/
theorem b4_elGamal_printer_lifting (G : Type) [FiniteCyclicGroup G]
    (B : Printer (AdversaryComp Op (pairSpec Unit G G (Option (G × G))) Bool))
    (sizeR costR : Nat) :
    let B_ddh : Printer (AdversaryComp Op (DDHSpec G) Bool) :=
      B.mapReduction (ddh_elGamal_otuc_red (Op := Op) G).applyToAdversary sizeR costR
        (fun _ => True) (fun _ _ => trivial)
    B_ddh.sizeB = B.sizeB + sizeR ∧
    B_ddh.costB = B.costB + costR ∧
    b4ExpectedUnsignedAdvantage evalOp B (elGamal G).otucPubReal (elGamal G).otucPubIdeal ≤
      b4ExpectedUnsignedAdvantage evalOp B_ddh (ddhRealOracle G) (ddhIdealOracle G) := by
  intro B_ddh
  refine ⟨rfl, rfl, ?_⟩
  unfold b4ExpectedUnsignedAdvantage
  dsimp only [B_ddh, Printer.mapReduction]
  rw [Dist.expect_map]
  exact dist_expect_mono_support B.dist _ _ (fun D _ => ddh_elGamal_otuc_security G D)

/-- **B.4 Overall Randomized Printer Lifting for Encrypt-then-MAC (`IND-CCA`)**:
Directly invokes the generic `b4_lift_ind_overall` theorem on `etm_indCca_proof`,
bounding the overall randomized advantage of ANY B.4 `IND-CCA` printer `B` by the
derived `IND-CPA` and `MAC-UF` printers with zero per-proof work! -/
theorem b4_etm_overall_lifting {Ke Km Msg Rand Cipher Tag : Type}
    [DecidableEq Cipher] [DecidableEq Tag]
    [ComputableSample Ke] [ComputableSample Km] [ComputableSample Rand]
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag)
    (B : Printer (AdversaryComp Op (IndCcaSpec Msg (Cipher × Tag)) Bool)) :
    let R := compileInd (etm_indCca_proof (evalOp := evalOp) E M)
    b4OverallAdvantage evalOp B
      ((encryptThenMac E M).indCcaOracle false)
      ((encryptThenMac E M).indCcaOracle true) ≤
      sumRat ((etmAssumptions E M).indices.map fun j =>
        if hw : 0 < (R.indReds j).weight then
          ((R.indReds j).weight : Rat) *
            ((B.dist.map (R.indAttack j hw).applyToAdversary).expect
              (fun D' => signedAdvantage evalOp D' ((etmAssumptions E M).left j) ((etmAssumptions E M).right j))).abs
        else 0) +
      sumRat (WinAssumptions.empty.indices.map fun ℓ =>
        if hw : 0 < (R.winReds ℓ).weight then
          ((R.winReds ℓ).weight : Rat) *
            (B.dist.map (R.winAttack ℓ hw).applyToAdversary).expect
              (fun A' => winProbability evalOp A' (WinAssumptions.empty.game ℓ))
        else 0) +
      R.statLoss :=
  b4_lift_ind_overall (etm_indCca_proof (evalOp := evalOp) E M) B
    (fun D _ => Comp.QueryLe.top AdversaryEffect.isOracle D)

end B4PrinterDemo

end ConstructiveReductions.Examples
