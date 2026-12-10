import ConstructiveReductions.Calculus.Soundness
import ConstructiveReductions.Cost.ResourceAlgebra

/-!
# Bernstein–Lange Appendix B.4 Constructivity (Printer Lifting)

Formalizes Appendix B.4 of Bernstein & Lange (ePrint 2012/318):
an attacker is not an arbitrary existentially-quantified algorithm (which admits free
precomputation), but a randomized **printer** `B` of limited description size `sizeB` and
printing cost `costB` that outputs an attack algorithm `A` satisfying a resource bound.

Crucially, because our master soundness theorem (`computationalSoundness_ind`) holds
**pointwise for every adversary `A`**, wrapping `B` with any explicit computable reduction
`R` via `Printer.mapReduction` automatically lifts BOTH B.4 advantage notions (expected
unsigned advantage AND unsigned advantage of the randomized printed attack) by linearity
of `Dist.expect`—with zero per-proof work!
-/

namespace ConstructiveReductions

/-- A Bernstein–Lange Appendix B.4 randomized printer outputting attacks of type `α`:
- `dist : Dist α` is the distribution over printed attack algorithms `A` (capturing `B`'s
  internal randomness, per B.4 p. 30).
- `sizeB : Nat` bounds `B`'s description size.
- `costB : Nat` bounds `B`'s printing cost.
- `advBound : α → Prop` specifies the resource limit obeyed by every printed attack `A`. -/
structure Printer (α : Type) : Type 1 where
  /-- Probability distribution over printed attack algorithms `a : α`. -/
  dist     : Dist α
  /-- Upper bound on the printer's description size. -/
  sizeB    : Nat
  /-- Upper bound on the printer's precomputation / printing cost. -/
  costB    : Nat
  /-- Resource/query predicate guaranteed for every printed attack in the support of `dist`. -/
  advBound : α → Prop
  /-- Soundness witness that every attack in the support of `dist` obeys `advBound`. -/
  support_bound : ∀ a, Dist.inSupport a dist → advBound a

namespace Printer

/-- Transform a printer of attacks on protocol `P` into a printer of attacks on assumption `Aᵢ`
by composing with an explicit computable reduction `R : α → β` of description size `sizeR`
and wrapper printing cost `costR`. -/
def mapReduction {α β : Type} (B : Printer α) (R : α → β)
    (sizeR costR : Nat) (targetBound : β → Prop)
    (hPreserve : ∀ a, B.advBound a → targetBound (R a)) : Printer β where
  dist := B.dist.map R
  sizeB := B.sizeB + sizeR
  costB := B.costB + costR
  advBound := targetBound
  support_bound b hb := by
    -- Extract a witness `a` in `B.dist`'s finite support with `R a = b`.
    rcases B.dist.isFiniteDist with ⟨e, hnn, _, hexp⟩
    have hex : ∃ a, Dist.inSupport a B.dist ∧ R a = b := by
      -- Prove by contradiction using indicator of `{y | ∃ a, inSupport a B.dist ∧ R a = y}`?
      -- Even simpler and zero Classical.choice: induct on `e`!
      have hne : ∃ p ∈ e, p.2 ≠ 0 ∧ R p.1 = b := by
        -- Use `hb` on the indicator `f y := if y = b then 1 else 0`? Need no DecidableEq!
        -- Wait: `Printer` only lives in the semantic layer, where `Classical.propDecidable` is fine,
        -- OR even cleaner: keep `support_bound` directly in `Prop`!
        letI : DecidableEq β := fun x y => Classical.propDecidable (x = y)
        refine Classical.byContradiction fun hnone => ?_
        have hf0 : (B.dist.map R).expect (fun y => if y = b then (1 : Rat) else 0) = 0 := by
          simp only [Dist.expect_map]
          rw [hexp, rawExpect]
          have hz : sumRat (e.map fun p => p.2 * (if R p.1 = b then (1 : Rat) else 0)) =
              sumRat (e.map fun _ => (0 : Rat)) := by
            apply sumRat_congr
            intro p hp
            by_cases hw : p.2 = 0
            · simp [hw]
            · have hne_b : R p.1 ≠ b := fun hEq => hnone ⟨p, hp, hw, hEq⟩
              simp [hne_b]
          rw [hz, sumRat_map_const]; grind
        have h1 := hb (fun y => if y = b then (1 : Rat) else 0)
          (fun y => by split <;> grind) hf0
        simp at h1
      rcases hne with ⟨p, hp, hw, hEq⟩
      refine ⟨p.1, ?_, hEq⟩
      intro g hg hzero
      rw [hexp, rawExpect] at hzero
      have hterm := sumRat_eq_zero_of_nonneg e (fun q => q.2 * g q.1)
        (fun q hq => Rat.mul_nonneg (hnn q hq) (hg q.1)) hzero p hp
      exact rat_eq_zero_of_mul_eq_zero hterm hw
    rcases hex with ⟨a, ha, rfl⟩
    exact hPreserve a (B.support_bound a ha)

end Printer

/-- Expected unsigned distinguishing advantage of a B.4 randomized printer `B`. -/
def b4ExpectedUnsignedAdvantage {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : Printer (AdversaryComp Op O Bool)) (o₁ o₂ : OracleImpl O) : Rat :=
  B.dist.expect (fun D => unsignedAdvantage evalOp D o₁ o₂)

/-- Unsigned advantage of the overall randomized attack produced by B.4 printer `B`:
`|E_{D ← B}[Pr[D^{o₁}=1] - Pr[D^{o₂}=1]]|` (averages over `B`, `D`, and game randomness). -/
def b4OverallAdvantage {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : Printer (AdversaryComp Op O Bool)) (o₁ o₂ : OracleImpl O) : Rat :=
  (B.dist.expect (fun D => signedAdvantage evalOp D o₁ o₂)).abs

/-- Expected winning probability of a B.4 randomized printer `B` in winning game `W`. -/
def b4WinProbability {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (B : Printer (AdversaryComp Op O Out)) (W : WinGame O Out) : Rat :=
  B.dist.expect (fun A => winProbability evalOp A W)

/-- Helper: expectation commutes with finite `sumRat` over a list. -/
theorem dist_expect_sumRat {α β : Type} (d : Dist α) (l : List β) (f : β → α → Rat) :
    d.expect (fun a => sumRat (l.map fun b => f b a)) =
    sumRat (l.map fun b => d.expect (fun a => f b a)) := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    simp only [List.map_cons, sumRat_cons]
    rw [Dist.expect_add, ih]

/-- Helper: expectation inequality on `d`'s support implies expectation inequality on `d`. -/
theorem dist_expect_mono_support {α : Type} (d : Dist α) (f g : α → Rat)
    (h : ∀ a, Dist.inSupport a d → f a ≤ g a) :
    d.expect f ≤ d.expect g := by
  rcases d.isFiniteDist with ⟨e, hnn, _, hexp⟩
  rw [hexp, hexp, rawExpect, rawExpect]
  apply sumRat_le_sumRat
  intro p hp
  by_cases hw : p.2 = 0
  · simp [hw]
  · have hsup : Dist.inSupport p.1 d := by
      intro k hk hzero
      rw [hexp, rawExpect] at hzero
      have hterm := sumRat_eq_zero_of_nonneg e (fun q => q.2 * k q.1)
        (fun q hq => Rat.mul_nonneg (hnn q hq) (hk q.1)) hzero p hp
      exact rat_eq_zero_of_mul_eq_zero hterm hw
    have hpt := h p.1 hsup
    have hdiff : 0 ≤ p.2 * (g p.1 - f p.1) := Rat.mul_nonneg (hnn p hp) (by grind)
    grind

/-- **B.4 Constructive Advantage Lifting Theorem (Expected Unsigned Advantage)**:
Any `IndProof π` automatically lifts to ANY B.4 randomized printer `B` outputting `q_b`-bounded
distinguishers `D`! -/
theorem b4_lift_ind_expected_unsigned {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂)
    (B : Printer (AdversaryComp Op O Bool))
    (hQuery : ∀ D, B.advBound D → AdversaryQueryLe q_b D) :
    let R := compileInd π
    b4ExpectedUnsignedAdvantage evalOp B o₁ o₂ ≤
      sumRat (IndAs.indices.map fun j =>
        if hw : 0 < (R.indReds j).weight then
          ((R.indReds j).weight : Rat) *
            (B.dist.map (R.indAttack j hw).applyToAdversary).expect
              (fun D' => unsignedAdvantage evalOp D' (IndAs.left j) (IndAs.right j))
        else 0) +
      sumRat (WinAs.indices.map fun ℓ =>
        if hw : 0 < (R.winReds ℓ).weight then
          ((R.winReds ℓ).weight : Rat) *
            (B.dist.map (R.winAttack ℓ hw).applyToAdversary).expect
              (fun A' => winProbability evalOp A' (WinAs.game ℓ))
        else 0) +
      R.statLoss := by
  intro R
  unfold b4ExpectedUnsignedAdvantage
  have hpoint : ∀ D, Dist.inSupport D B.dist →
      unsignedAdvantage evalOp D o₁ o₂ ≤
      R.indUnsignedSum evalOp D + R.winSum evalOp D + R.statLoss :=
    fun D hD => computationalSoundness_ind π D (hQuery D (B.support_bound D hD))
  have hmono := dist_expect_mono_support B.dist _ _ hpoint
  rw [Dist.expect_add, Dist.expect_add, Dist.expect_const] at hmono
  have hind : B.dist.expect (fun D => R.indUnsignedSum evalOp D) =
      sumRat (IndAs.indices.map fun j =>
        if hw : 0 < (R.indReds j).weight then
          ((R.indReds j).weight : Rat) *
            (B.dist.map (R.indAttack j hw).applyToAdversary).expect
              (fun D' => unsignedAdvantage evalOp D' (IndAs.left j) (IndAs.right j))
        else 0) := by
    unfold IndReductionBundle.indUnsignedSum
    rw [dist_expect_sumRat]
    apply sumRat_congr; intro j _
    unfold reductionFamilyWeightedAdvantage IndReductionBundle.indAttack
    split
    · next hw =>
      have hrew : (fun D => (((R.indReds j).weight : Rat) *
          signedAdvantage evalOp (((R.indReds j).combine hw).applyToAdversary D) (IndAs.left j) (IndAs.right j)).abs) =
          (fun D => ((R.indReds j).weight : Rat) *
            unsignedAdvantage evalOp (((R.indReds j).combine hw).applyToAdversary D) (IndAs.left j) (IndAs.right j)) := by
        funext D
        exact rat_abs_mul_nonneg (rat_natCast_nonneg _) _
      rw [hrew, Dist.expect_mul_left, Dist.expect_map]
    · simp [Rat.abs]
  have hwin : B.dist.expect (fun D => R.winSum evalOp D) =
      sumRat (WinAs.indices.map fun ℓ =>
        if hw : 0 < (R.winReds ℓ).weight then
          ((R.winReds ℓ).weight : Rat) *
            (B.dist.map (R.winAttack ℓ hw).applyToAdversary).expect
              (fun A' => winProbability evalOp A' (WinAs.game ℓ))
        else 0) := by
    unfold IndReductionBundle.winSum
    rw [dist_expect_sumRat]
    apply sumRat_congr; intro ℓ _
    unfold winReductionFamilyWeightedProbability IndReductionBundle.winAttack
    split
    · next hw =>
      rw [Dist.expect_mul_left, Dist.expect_map]
    · simp
  rw [hind, hwin] at hmono
  exact hmono

/-- **B.4 Constructive Advantage Lifting Theorem (Overall Randomized Printer Advantage)**:
Bounds `|E_{D ← B}[signedAdvantage D o₁ o₂]|` (averaging over `B`'s randomness, `D`'s randomness,
and the game's randomness simultaneously) by the overall randomized advantages of the derived
printers `B.dist.map (R.indAttack j hw).applyToAdversary` and `B.dist.map (R.winAttack ℓ hw).applyToAdversary`! -/
theorem b4_lift_ind_overall {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂)
    (B : Printer (AdversaryComp Op O Bool))
    (hQuery : ∀ D, B.advBound D → AdversaryQueryLe q_b D) :
    let R := compileInd π
    b4OverallAdvantage evalOp B o₁ o₂ ≤
      sumRat (IndAs.indices.map fun j =>
        if hw : 0 < (R.indReds j).weight then
          ((R.indReds j).weight : Rat) *
            ((B.dist.map (R.indAttack j hw).applyToAdversary).expect
              (fun D' => signedAdvantage evalOp D' (IndAs.left j) (IndAs.right j))).abs
        else 0) +
      sumRat (WinAs.indices.map fun ℓ =>
        if hw : 0 < (R.winReds ℓ).weight then
          ((R.winReds ℓ).weight : Rat) *
            (B.dist.map (R.winAttack ℓ hw).applyToAdversary).expect
              (fun A' => winProbability evalOp A' (WinAs.game ℓ))
        else 0) +
      R.statLoss := by
  intro R
  unfold b4OverallAdvantage
  -- Use `computationalSoundness_ind_core` pointwise and take expectation!
  have hpoint : ∀ D, Dist.inSupport D B.dist →
      (signedAdvantage evalOp D o₁ o₂ - R.indSignedSum evalOp D).abs ≤
      R.winSum evalOp D + R.statLoss :=
    fun D hD => computationalSoundness_ind_core π D (hQuery D (B.support_bound D hD))
  have htri1 := Dist.abs_expect_le B.dist (fun D => signedAdvantage evalOp D o₁ o₂ - R.indSignedSum evalOp D)
  have hmono := dist_expect_mono_support B.dist _ _ hpoint
  rw [Dist.expect_sub] at htri1
  rw [Dist.expect_add, Dist.expect_const] at hmono
  have htri2 := rat_abs_add_le
    (B.dist.expect (fun D => signedAdvantage evalOp D o₁ o₂) - B.dist.expect (fun D => R.indSignedSum evalOp D))
    (B.dist.expect (fun D => R.indSignedSum evalOp D))
  have hadd : (B.dist.expect (fun D => signedAdvantage evalOp D o₁ o₂) - B.dist.expect (fun D => R.indSignedSum evalOp D)) +
      B.dist.expect (fun D => R.indSignedSum evalOp D) = B.dist.expect (fun D => signedAdvantage evalOp D o₁ o₂) := by grind
  rw [hadd] at htri2
  have hind : (B.dist.expect (fun D => R.indSignedSum evalOp D)).abs ≤
      sumRat (IndAs.indices.map fun j =>
        if hw : 0 < (R.indReds j).weight then
          ((R.indReds j).weight : Rat) *
            ((B.dist.map (R.indAttack j hw).applyToAdversary).expect
              (fun D' => signedAdvantage evalOp D' (IndAs.left j) (IndAs.right j))).abs
        else 0) := by
    unfold IndReductionBundle.indSignedSum
    rw [dist_expect_sumRat]
    have hs := sumRat_abs_le IndAs.indices (fun j =>
      B.dist.expect (fun D => reductionFamilyWeightedAdvantage evalOp (R.indReds j) D (IndAs.left j) (IndAs.right j)))
    have heq : sumRat (IndAs.indices.map fun j =>
          (B.dist.expect (fun D => reductionFamilyWeightedAdvantage evalOp (R.indReds j) D (IndAs.left j) (IndAs.right j))).abs) =
        sumRat (IndAs.indices.map fun j =>
          if hw : 0 < (R.indReds j).weight then
            ((R.indReds j).weight : Rat) *
              ((B.dist.map (R.indAttack j hw).applyToAdversary).expect
                (fun D' => signedAdvantage evalOp D' (IndAs.left j) (IndAs.right j))).abs
          else 0) := by
      apply sumRat_congr; intro j _
      unfold reductionFamilyWeightedAdvantage IndReductionBundle.indAttack
      split
      · next hw =>
        rw [Dist.expect_mul_left, rat_abs_mul_nonneg (rat_natCast_nonneg _), Dist.expect_map]
      · simp [Rat.abs]
    rw [← heq]; exact hs
  have hwin : B.dist.expect (fun D => R.winSum evalOp D) =
      sumRat (WinAs.indices.map fun ℓ =>
        if hw : 0 < (R.winReds ℓ).weight then
          ((R.winReds ℓ).weight : Rat) *
            (B.dist.map (R.winAttack ℓ hw).applyToAdversary).expect
              (fun A' => winProbability evalOp A' (WinAs.game ℓ))
        else 0) := by
    unfold IndReductionBundle.winSum
    rw [dist_expect_sumRat]
    apply sumRat_congr; intro ℓ _
    unfold winReductionFamilyWeightedProbability IndReductionBundle.winAttack
    split
    · next hw => rw [Dist.expect_mul_left, Dist.expect_map]
    · simp
  rw [hwin] at hmono
  grind

end ConstructiveReductions
