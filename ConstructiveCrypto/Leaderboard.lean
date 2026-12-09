import ConstructiveCrypto.Cost.ResourceAlgebra
import ConstructiveCrypto.Examples.Proofs.DDHImpliesElGamalIndCPAPub
import ConstructiveCrypto.Examples.Showcases.LubyRackoffFeistel
import ConstructiveCrypto.Examples.Showcases.ElGamalTightIndCpaPub

/-!
# Verified Constructive Proof Leaderboards (`ConstructiveCrypto.Leaderboard`)

Turns constructive cryptography into a **machine-checked competitive benchmark**:

- A `SingleIndChallenge` fixes a target indistinguishability game (`target`), an underlying
  assumption (`assump`), an adversary query bound (`qBound`), an opaque primitive-operation
  signature (`Op`, `evalOp`), and an honest Bernstein–Lange `ATCost` model (`costModel`).
- A `SingleIndSubmission ch` is a **kernel-verified** constructive reduction proof:
  it supplies an explicit computable `ReductionFamily`, proves its concrete advantage bound
  with tightness weight `w` and statistical loss `δ`, and proves worst-case `initCost` and
  `stepCost` bounds under `ch.costModel` (so no hidden computation can bypass the cost meter).
- From verified submissions, we extract `SubmissionMetrics`, compute strict Pareto dominance
  (`SubmissionMetrics.dominates`) and Pareto frontiers (`paretoFrontier`), evaluate the
  **Bernstein–Lange Cost/Advantage Ratio** (`SubmissionMetrics.blCostRatio`), and render
  formatted leaderboards (`renderLeaderboard`).

Includes two live, fully verified leaderboards:
1. **3-Round Luby–Rackoff Feistel (`PRF → PRP`)**: `feistelTightSubmission` **strictly dominates**
   `feistelCoarseSubmission` for all `q ≥ 1` (`feistelLeaderboard_tight_dominates_coarse`).
2. **ElGamal Multi-Message `IND-CPA-Pub` (`DDH → IND-CPA-Pub`)** with an honest opaque
   `GroupOpSpec G` billing every group multiplication and exponentiation:
   `elGamalHybridSubmission` (weight `2q`, `δ = 0`, `stepCost = ⟨73, 135⟩`) and
   `elGamalTightSubmission` (weight `2`, `δ = 1/|G|`, `stepCost = ⟨145, 267⟩`) form a
   **machine-checked Pareto frontier** for all `q ≥ 2` (`elGamalLeaderboard_pareto_frontier`).
-/

namespace ConstructiveCrypto

open ConstructiveCrypto.Examples

/-! ## 1. Generic Verified Leaderboard Framework -/

/-- Every `ATCost` is non-negative (`ResourceAlgebra.zero ≤ x`). -/
theorem atCost_zero_le (x : ATCost) : ResourceAlgebra.le (ResourceAlgebra.zero : ATCost) x :=
  ⟨Nat.zero_le x.area, Nat.zero_le x.time⟩

/-- Closed-form formula for `ResourceAlgebra.repeatN n c` on `ATCost`. -/
theorem atCost_repeatN (n : Nat) (c : ATCost) :
    ResourceAlgebra.repeatN n c = ⟨n * c.area, n * c.time⟩ := by
  induction n with
  | zero => simp [ResourceAlgebra.repeatN, ResourceAlgebra.zero]
  | succ k ih =>
    simp only [ResourceAlgebra.repeatN, ih, ResourceAlgebra.seq]
    have h1 : c.area + k * c.area = (k + 1) * c.area := by grind
    have h2 : c.time + k * c.time = (k + 1) * c.time := by grind
    rw [h1, h2]

/-- A machine-checked benchmark challenge for a single-assumption indistinguishability reduction
from `assump` to `target` against `qBound`-query adversaries under an honest `ATCost` model. -/
structure SingleIndChallenge where
  /-- Human-readable challenge title. -/
  title : String
  /-- Index type for typed primitive operations billed under `costModel`. -/
  OpI : Type
  /-- Oracle signature of typed primitive operations. -/
  Op : OracleSpec OpI
  /-- Concrete evaluator for typed primitive operations. -/
  evalOp : OpEval Op
  /-- Query index type of the target security game. -/
  I_target : Type
  /-- Oracle signature of the target security game. -/
  O_target : OracleSpec I_target
  /-- Target indistinguishability game (`left` vs `right`). -/
  target : IndGame O_target
  /-- Query index type of the underlying hardness assumption. -/
  I_assump : Type
  /-- Oracle signature of the underlying hardness assumption. -/
  O_assump : OracleSpec I_assump
  /-- Underlying assumption indistinguishability game (`left` vs `right`). -/
  assump : IndGame O_assump
  /-- Query bound `q` on target-game adversaries (`AdversaryQueryLe (.ofNat qBound)`). -/
  qBound : Nat
  /-- Honest Bernstein–Lange `ATCost` model billing oracle, randomness, op, and state costs. -/
  costModel : CostModel OpI I_assump ATCost

/-- A **kernel-verified** constructive proof submission to a `SingleIndChallenge`.
Every metric (tightness weight, statistical loss, initialization cost, and per-query cost)
is backed by a Lean proof rather than self-reported metadata. -/
structure SingleIndSubmission (ch : SingleIndChallenge) where
  /-- Human-readable label for this proof submission. -/
  name : String
  /-- Explicit computable reduction family converting target attacks into assumption attacks. -/
  family : ReductionFamily ch.Op ch.O_assump ch.O_target
  /-- Proof that `family.weight > 0` so `family.combine` compiles to a single standalone attack. -/
  weightPos : 0 < family.weight
  /-- Proven additive statistical / information-theoretic loss `δ`. -/
  statLoss : Rat
  /-- Proof that the statistical loss is non-negative (`0 ≤ δ`). -/
  statLossNonneg : 0 ≤ statLoss
  /-- Machine-checked concrete security reduction theorem against all `qBound`-query adversaries. -/
  soundness :
    ∀ (D : AdversaryComp ch.Op ch.O_target Bool),
      AdversaryQueryLe (.ofNat ch.qBound) D →
      unsignedAdvantage ch.evalOp D ch.target.left ch.target.right ≤
      (family.weight : Rat) *
        unsignedAdvantage ch.evalOp ((family.combine weightPos).applyToAdversary D)
          ch.assump.left ch.assump.right + statLoss
  /-- Proven worst-case `ATCost` of reduction initialization across all branches. -/
  initCost : ATCost
  /-- Proven worst-case per-query `ATCost` of reduction query handling across all branches. -/
  stepCost : ATCost
  /-- Proof that every branch's `initialState` respects `initCost` under `ch.costModel`. -/
  initCost_sound :
    ∀ idx : Fin family.weight,
      AdversaryCostLe ch.costModel initCost (family.select idx).red.initialState
  /-- Proof that every branch's query handler respects `stepCost` under `ch.costModel`. -/
  stepCost_sound :
    ∀ (idx : Fin family.weight) q₂,
      ReductionCostLe ch.costModel stepCost ((family.select idx).red.queries q₂)

/-- End-to-end derived `ATCost` bound for the compiled combined attack
`(sub.family.combine sub.weightPos).applyToAdversary D` via `reductionFamily_combine_costBound`. -/
theorem SingleIndSubmission.combinedCostBound {ch : SingleIndChallenge}
    (sub : SingleIndSubmission ch) (D : AdversaryComp ch.Op ch.O_target Bool) (c_D : ATCost)
    (hD : AdversaryCostLe
      { oracleCost := fun _ => sub.stepCost
        randCost := ch.costModel.randCost
        opCost := ch.costModel.opCost
        readCost := ch.costModel.readCost
        writeCost := ch.costModel.writeCost } c_D D) :
    AdversaryCostLe ch.costModel
      (ResourceAlgebra.seq
        (ch.costModel.randCost (.uniformFin sub.family.weight sub.weightPos))
        (ResourceAlgebra.seq sub.initCost c_D))
      ((sub.family.combine sub.weightPos).applyToAdversary D) :=
  reductionFamily_combine_costBound ch.costModel atCost_zero_le sub.family sub.weightPos
    sub.initCost sub.stepCost sub.initCost_sound sub.stepCost_sound D c_D hD

/-- Total proven `ATCost` reduction overhead for a `ch.qBound`-query adversary:
one branch-selection draw plus `initCost` plus `ch.qBound` invocations of `stepCost`. -/
def SingleIndSubmission.totalOverheadAT {ch : SingleIndChallenge}
    (sub : SingleIndSubmission ch) : ATCost :=
  ResourceAlgebra.seq
    (ch.costModel.randCost (.uniformFin sub.family.weight sub.weightPos))
    (ResourceAlgebra.seq sub.initCost (ResourceAlgebra.repeatN ch.qBound sub.stepCost))

/-- Extracted quantitative metrics of a verified `SingleIndSubmission` for ranking and comparison. -/
structure SubmissionMetrics where
  /-- Human-readable submission name. -/
  name : String
  /-- Tightness multiplier `w` (smaller is better). -/
  weight : Nat
  /-- Additive statistical loss `δ` (smaller is better). -/
  statLoss : Rat
  /-- Proven worst-case initialization `ATCost` (smaller is better). -/
  initCost : ATCost
  /-- Proven worst-case per-query `ATCost` (smaller is better). -/
  stepCost : ATCost
  /-- Proven total reduction overhead `ATCost` across `qBound` queries (smaller is better). -/
  totalOverheadAT : ATCost
  deriving DecidableEq, Repr

/-- Extract `SubmissionMetrics` directly from a kernel-verified `SingleIndSubmission`. -/
def SingleIndSubmission.metrics {ch : SingleIndChallenge}
    (sub : SingleIndSubmission ch) : SubmissionMetrics where
  name            := sub.name
  weight          := sub.family.weight
  statLoss        := sub.statLoss
  initCost        := sub.initCost
  stepCost        := sub.stepCost
  totalOverheadAT := sub.totalOverheadAT

/-- Strict Pareto dominance: `a.dominates b` holds iff `a` is at least as good as `b` on all four
axes (`weight`, `statLoss`, `totalOverheadAT.area`, `totalOverheadAT.time`) and strictly better on
at least one axis. -/
def SubmissionMetrics.dominates (a b : SubmissionMetrics) : Bool :=
  let allLe :=
    decide (a.weight ≤ b.weight) &&
    decide (a.statLoss ≤ b.statLoss) &&
    decide (a.totalOverheadAT.area ≤ b.totalOverheadAT.area) &&
    decide (a.totalOverheadAT.time ≤ b.totalOverheadAT.time)
  let anyLt :=
    decide (a.weight < b.weight) ||
    decide (a.statLoss < b.statLoss) ||
    decide (a.totalOverheadAT.area < b.totalOverheadAT.area) ||
    decide (a.totalOverheadAT.time < b.totalOverheadAT.time)
  allLe && anyLt

/-- Returns `true` iff no entry in `entries` strictly Pareto-dominates `m`. -/
def SubmissionMetrics.isParetoOptimal (entries : List SubmissionMetrics)
    (m : SubmissionMetrics) : Bool :=
  !(entries.any fun other => other.dominates m)

/-- Extracts the Pareto-optimal frontier from a list of verified `SubmissionMetrics`. -/
def paretoFrontier (entries : List SubmissionMetrics) : List SubmissionMetrics :=
  entries.filter (SubmissionMetrics.isParetoOptimal entries)

/-- **Bernstein–Lange Cost/Advantage Ratio** (`blCostRatio`):
given a hypothetical target-game adversary with cost `advAT` and advantage `advEps`,
computes `AT(R(D)) / eps_assump` where:
- `AT(R(D)) = (advAT ⬝ m.totalOverheadAT).product` (total silicon area × time of the compiled attack),
- `eps_assump = (advEps - m.statLoss) / m.weight` (guaranteed advantage against the assumption).
Lower is better (fewer AT units per unit of assumption advantage); returns `none` if `advEps ≤ m.statLoss`
or `m.weight = 0` (vacuous security guarantee at `advEps`). -/
def SubmissionMetrics.blCostRatio (advAT : ATCost) (advEps : Rat)
    (m : SubmissionMetrics) : Option Rat :=
  if m.weight = 0 then
    none
  else if advEps ≤ m.statLoss then
    none
  else
    let totalAT : ATCost := ResourceAlgebra.seq advAT m.totalOverheadAT
    let epsAssump : Rat := (advEps - m.statLoss) / (m.weight : Rat)
    some ((totalAT.product : Rat) / epsAssump)

/-! ### Leaderboard Formatting Helpers -/

/-- Right-pad a string with spaces to width `w`. -/
private def padRight (s : String) (w : Nat) : String :=
  if s.length ≥ w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')

/-- Format a rational number as a fixed-precision decimal string with `digits` places. -/
def ratToDecimalString (r : Rat) (digits : Nat := 6) : String :=
  let neg := r < 0
  let ar : Rat := if neg then -r else r
  let scale : Nat := 10 ^ digits
  let numScaled : Nat := ar.num.natAbs * scale
  let q : Nat := numScaled / ar.den
  let intPart : Nat := q / scale
  let fracPart : Nat := q % scale
  let fracStr := toString fracPart
  let fracPadded :=
    if fracStr.length ≥ digits then fracStr
    else String.ofList (List.replicate (digits - fracStr.length) '0') ++ fracStr
  (if neg then "-" else "") ++ toString intPart ++ "." ++ fracPadded

/-- Render a formatted ASCII leaderboard table showing verified metrics, Bernstein–Lange B–L
cost/advantage ratio at `(advAT, advEps)`, and Pareto-optimality status. -/
def renderLeaderboard (title : String) (advAT : ATCost) (advEps : Rat)
    (entries : List SubmissionMetrics) : String :=
  let colHeader :=
    padRight "Submission" 24 ++ " | " ++
    padRight "Weight" 7 ++ " | " ++
    padRight "StatLoss" 10 ++ " | " ++
    padRight "Step (A,T)" 12 ++ " | " ++
    padRight "Total (A,T)" 15 ++ " | " ++
    padRight "B-L AT/eps" 14 ++ " | " ++
    "Status"
  let header :=
    s!"=== Verified Leaderboard: {title} ===\n" ++
    s!"Adversary profile: AT=({advAT.area}, {advAT.time}), eps={ratToDecimalString advEps 4}\n" ++
    colHeader
  let sep := String.ofList (List.replicate colHeader.length '-')
  let rows := entries.map fun m =>
    let status := if m.isParetoOptimal entries then "[PARETO]" else "[DOMINATED]"
    let blStr := match m.blCostRatio advAT advEps with
      | some sc => ratToDecimalString sc 1
      | none    => "vacuous"
    let stepStr := s!"({m.stepCost.area},{m.stepCost.time})"
    let totStr  := s!"({m.totalOverheadAT.area},{m.totalOverheadAT.time})"
    padRight m.name 24 ++ " | " ++
    padRight (toString m.weight) 7 ++ " | " ++
    padRight (ratToDecimalString m.statLoss 6) 10 ++ " | " ++
    padRight stepStr 12 ++ " | " ++
    padRight totStr 15 ++ " | " ++
    padRight blStr 14 ++ " | " ++
    status
  String.intercalate "\n" (header :: sep :: rows)

/-! ### Reusable `AdversaryCostLe` / `ReductionCostLe` Helpers -/

private theorem adversaryCostLe_query {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} (q : O_I) :
    AdversaryCostLe M (M.oracleCost q) (AdversaryComp.query (Op := Op) (O := O) q) := by
  have h := AdversaryCostLe.call (M := M) (Op := Op) (O := O) (.oracle q) Comp.pure (fun r => AdversaryCostLe.pure r)
  rw [CostModel.adversaryStepCost, ra.seq_zero_right] at h
  exact h

private theorem adversaryCostLe_sample {OpI O_I R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (α : Type) [s : ComputableSample α] :
    AdversaryCostLe M (M.randCost (.uniformFin s.card s.card_pos))
      (AdversaryComp.sample (Op := Op) (O := O) α) := by
  have h := AdversaryCostLe.call (M := M) (Op := Op) (O := O)
    (.rand (.uniformFin s.card s.card_pos)) (fun i => Comp.pure (s.decode i))
    (fun i => AdversaryCostLe.pure (s.decode i))
  rw [CostModel.adversaryStepCost, ra.seq_zero_right] at h
  exact h

private theorem reductionCostLe_get {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} :
    ReductionCostLe M M.readCost (ReductionComp.get (Op := Op) (O := O) (S := S)) := by
  have h := ReductionCostLe.call (M := M) (Op := Op) (O := O) (S := S)
    .getState Comp.pure (fun s => ReductionCostLe.pure s)
  rw [CostModel.reductionStepCost, ra.seq_zero_right] at h
  exact h

private theorem reductionCostLe_set {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} (s : S) :
    ReductionCostLe M M.writeCost (ReductionComp.set (Op := Op) (O := O) s) := by
  have h := ReductionCostLe.call (M := M) (Op := Op) (O := O) (S := S)
    (.setState s) Comp.pure (fun u => ReductionCostLe.pure u)
  rw [CostModel.reductionStepCost, ra.seq_zero_right] at h
  exact h

private theorem reductionCostLe_query {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} (q : O_I) :
    ReductionCostLe M (M.oracleCost q) (ReductionComp.query (Op := Op) (O := O) (S := S) q) := by
  have h := ReductionCostLe.call (M := M) (Op := Op) (O := O) (S := S)
    (.oracle q) Comp.pure (fun r => ReductionCostLe.pure r)
  rw [CostModel.reductionStepCost, ra.seq_zero_right] at h
  exact h

private theorem reductionCostLe_sample {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (α : Type) [s : ComputableSample α] :
    ReductionCostLe M (M.randCost (.uniformFin s.card s.card_pos))
      (ReductionComp.sample (Op := Op) (O := O) (S := S) α) := by
  have h := ReductionCostLe.call (M := M) (Op := Op) (O := O) (S := S)
    (.rand (.uniformFin s.card s.card_pos)) (fun i => Comp.pure (s.decode i))
    (fun i => ReductionCostLe.pure (s.decode i))
  rw [CostModel.reductionStepCost, ra.seq_zero_right] at h
  exact h

private theorem reductionCostLe_op {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I} (p : OpI) :
    ReductionCostLe M (M.opCost p) (ReductionComp.op (Op := Op) (O := O) (S := S) p) := by
  have h := ReductionCostLe.call (M := M) (Op := Op) (O := O) (S := S)
    (.op p) Comp.pure (fun y => ReductionCostLe.pure y)
  rw [CostModel.reductionStepCost, ra.seq_zero_right] at h
  exact h

private theorem reductionFamily_single_initCost {OpI I₁ I₂ R : Type} [ResourceAlgebra R]
    {M : CostModel OpI I₁ R} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {r : OrientedReduction Op O₁ O₂} {c : R}
    (h : AdversaryCostLe M c r.red.initialState) :
    ∀ idx : Fin (ReductionFamily.single r).weight,
      AdversaryCostLe M c ((ReductionFamily.single r).select idx).red.initialState :=
  fun _ => h

private theorem reductionFamily_single_stepCost {OpI I₁ I₂ R : Type} [ResourceAlgebra R]
    {M : CostModel OpI I₁ R} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {r : OrientedReduction Op O₁ O₂} {c : R}
    (h : ∀ q₂, ReductionCostLe M c (r.red.queries q₂)) :
    ∀ (idx : Fin (ReductionFamily.single r).weight) q₂,
      ReductionCostLe M c (((ReductionFamily.single r).select idx).red.queries q₂) :=
  fun _ q₂ => h q₂

private theorem obsEq_probBool_eq {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    {o₁ o₂ : OracleImpl O} (h : ObsEq o₁ o₂) (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) :
    Dist.probBool (AdversaryComp.run evalOp D o₁) =
    Dist.probBool (AdversaryComp.run evalOp D o₂) := by
  have h0 := h evalOp D (Comp.QueryLe.top _ D)
  unfold unsignedAdvantage signedAdvantage at h0
  have habs := rat_abs_nonneg (Dist.probBool (AdversaryComp.run evalOp D o₁) - Dist.probBool (AdversaryComp.run evalOp D o₂))
  have hle : Dist.probBool (AdversaryComp.run evalOp D o₁) - Dist.probBool (AdversaryComp.run evalOp D o₂) ≤
      (Dist.probBool (AdversaryComp.run evalOp D o₁) - Dist.probBool (AdversaryComp.run evalOp D o₂)).abs :=
    rat_le_abs _
  have hneg : -(Dist.probBool (AdversaryComp.run evalOp D o₁) - Dist.probBool (AdversaryComp.run evalOp D o₂)) ≤
      (Dist.probBool (AdversaryComp.run evalOp D o₁) - Dist.probBool (AdversaryComp.run evalOp D o₂)).abs :=
    rat_neg_le_abs _
  grind

private theorem reductionFamily_append_initCost {OpI I₁ I₂ R : Type} [ResourceAlgebra R]
    {M : CostModel OpI I₁ R} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {f₁ f₂ : ReductionFamily Op O₁ O₂} {c : R}
    (h₁ : ∀ idx : Fin f₁.weight, AdversaryCostLe M c (f₁.select idx).red.initialState)
    (h₂ : ∀ idx : Fin f₂.weight, AdversaryCostLe M c (f₂.select idx).red.initialState) :
    ∀ idx : Fin (ReductionFamily.append f₁ f₂).weight,
      AdversaryCostLe M c ((ReductionFamily.append f₁ f₂).select idx).red.initialState := by
  intro idx
  by_cases h : idx.val < f₁.weight
  · have hsel : (ReductionFamily.append f₁ f₂).select idx = f₁.select ⟨idx.val, h⟩ := by
      simp only [ReductionFamily.select, h, ↓reduceDIte]
    rw [hsel]; exact h₁ _
  · have hsel : (ReductionFamily.append f₁ f₂).select idx =
        f₂.select ⟨idx.val - f₁.weight, by have := idx.isLt; simp only [ReductionFamily.weight] at this; omega⟩ := by
      simp only [ReductionFamily.select, h, ↓reduceDIte]
    rw [hsel]; exact h₂ _

private theorem reductionFamily_append_stepCost {OpI I₁ I₂ R : Type} [ResourceAlgebra R]
    {M : CostModel OpI I₁ R} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {f₁ f₂ : ReductionFamily Op O₁ O₂} {c : R}
    (h₁ : ∀ (idx : Fin f₁.weight) q₂, ReductionCostLe M c ((f₁.select idx).red.queries q₂))
    (h₂ : ∀ (idx : Fin f₂.weight) q₂, ReductionCostLe M c ((f₂.select idx).red.queries q₂)) :
    ∀ (idx : Fin (ReductionFamily.append f₁ f₂).weight) q₂,
      ReductionCostLe M c (((ReductionFamily.append f₁ f₂).select idx).red.queries q₂) := by
  intro idx q₂
  by_cases h : idx.val < f₁.weight
  · have hsel : (ReductionFamily.append f₁ f₂).select idx = f₁.select ⟨idx.val, h⟩ := by
      simp only [ReductionFamily.select, h, ↓reduceDIte]
    rw [hsel]; exact h₁ _ q₂
  · have hsel : (ReductionFamily.append f₁ f₂).select idx =
        f₂.select ⟨idx.val - f₁.weight, by have := idx.isLt; simp only [ReductionFamily.weight] at this; omega⟩ := by
      simp only [ReductionFamily.select, h, ↓reduceDIte]
    rw [hsel]; exact h₂ _ q₂

private theorem reductionFamily_family_initCost {OpI I₁ I₂ R : Type} [ResourceAlgebra R]
    {M : CostModel OpI I₁ R} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {n : Nat} {f : Fin n → ReductionFamily Op O₁ O₂} {c : R}
    (h : ∀ i (j : Fin (f i).weight), AdversaryCostLe M c ((f i).select j).red.initialState) :
    ∀ idx : Fin (ReductionFamily.family n f).weight,
      AdversaryCostLe M c ((ReductionFamily.family n f).select idx).red.initialState := by
  intro idx
  simp only [ReductionFamily.select]
  exact h _ _

private theorem reductionFamily_family_stepCost {OpI I₁ I₂ R : Type} [ResourceAlgebra R]
    {M : CostModel OpI I₁ R} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {n : Nat} {f : Fin n → ReductionFamily Op O₁ O₂} {c : R}
    (h : ∀ i (j : Fin (f i).weight) q₂, ReductionCostLe M c (((f i).select j).red.queries q₂)) :
    ∀ (idx : Fin (ReductionFamily.family n f).weight) q₂,
      ReductionCostLe M c (((ReductionFamily.family n f).select idx).red.queries q₂) := by
  intro idx q₂
  simp only [ReductionFamily.select]
  exact h _ _ q₂

/-! ## 2. Live Leaderboard 1: 3-Round Luby–Rackoff Feistel (`PRF → PRP`) -/

/-- Realistic `ATCost` model for the 3-Round Luby–Rackoff Feistel `PRF → PRP` challenge. -/
def feistelATCostModel (n : Nat) : CostModel Empty (BitVec n) ATCost where
  oracleCost _ := ⟨4, 4⟩
  randCost _   := ⟨2, 2⟩
  opCost e     := e.elim
  readCost     := ⟨1, 1⟩
  writeCost    := ⟨1, 1⟩

/-- The weight-3 `ReductionFamily` underlying `feistel3_prf_red F`. -/
def feistel3_prf_family {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ReductionFamily EmptySpec (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) :=
  ReductionFamily.append
    (ReductionFamily.single (Op := EmptySpec) { red := feistel3_red1 F, flip := false })
    (ReductionFamily.append
      (ReductionFamily.single (Op := EmptySpec) { red := feistel3_red2 F, flip := false })
      (ReductionFamily.single (Op := EmptySpec) { red := feistel3_red3 n, flip := false }))

/-- **Challenge 1**: 3-Round Luby–Rackoff Feistel `PRF → PRP` against `q`-query adversaries. -/
def feistelChallenge {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) : SingleIndChallenge where
  title     := s!"3-Round Luby-Rackoff Feistel (n={n}, q={q})"
  OpI       := Empty
  Op        := EmptySpec
  evalOp    := EmptyOpEval
  I_target  := BitVec n × BitVec n
  O_target  := PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)
  target    := SecurePRP (feistel3 F)
  I_assump  := BitVec n
  O_assump  := PRFSpec (BitVec n) (BitVec n)
  assump    := SecurePRF F
  qBound    := q
  costModel := feistelATCostModel n

private theorem feistel3_initCost_sound {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ∀ idx : Fin (feistel3_prf_family F).weight,
      AdversaryCostLe (feistelATCostModel n) ⟨4, 4⟩
        ((feistel3_prf_family F).select idx).red.initialState := by
  refine reductionFamily_append_initCost ?_ (reductionFamily_append_initCost ?_ ?_)
  · refine reductionFamily_single_initCost ?_
    dsimp only [feistel3_red1]
    refine AdversaryCostLe.mono
      (AdversaryCostLe.bind (adversaryCostLe_sample Key)
        (fun _ => AdversaryCostLe.map _ (adversaryCostLe_sample Key))) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_initCost ?_
    dsimp only [feistel3_red2]
    refine AdversaryCostLe.mono
      (AdversaryCostLe.map _ (adversaryCostLe_sample Key)) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_initCost ?_
    dsimp only [feistel3_red3]
    refine AdversaryCostLe.mono (AdversaryCostLe.pure _) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.zero]
    exact ⟨by omega, by omega⟩

private theorem feistel3_stepCost_sound {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ∀ (idx : Fin (feistel3_prf_family F).weight) p,
      ReductionCostLe (feistelATCostModel n) ⟨10, 10⟩
        (((feistel3_prf_family F).select idx).red.queries p) := by
  refine reductionFamily_append_stepCost ?_ (reductionFamily_append_stepCost ?_ ?_)
  · refine reductionFamily_single_stepCost (fun p => ?_)
    dsimp only [feistel3_red1]
    refine ReductionCostLe.mono
      (ReductionCostLe.bind reductionCostLe_get fun _ =>
       ReductionCostLe.bind (reductionCostLe_query p.2) fun _ =>
       ReductionCostLe.pure _) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_stepCost (fun p => ?_)
    dsimp only [feistel3_red2]
    refine ReductionCostLe.mono
      (ReductionCostLe.bind reductionCostLe_get fun st =>
       ReductionCostLe.bind (c₁ := (⟨3, 3⟩ : ATCost)) (c₂ := (⟨4, 4⟩ : ATCost))
         (by
           cases RFTable.lookup st.1 p.2 with
           | some y₁ =>
             refine ReductionCostLe.mono (ReductionCostLe.pure y₁) ?_
             dsimp only [ResourceAlgebra.le, ResourceAlgebra.zero]; exact ⟨by omega, by omega⟩
           | none =>
             refine ReductionCostLe.mono
               (ReductionCostLe.bind (reductionCostLe_sample (BitVec n)) fun y₁ =>
                ReductionCostLe.bind (reductionCostLe_set ((p.2, y₁) :: st.1, st.2)) fun _ =>
                ReductionCostLe.pure y₁) ?_
             dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
             exact ⟨by omega, by omega⟩)
         (fun y₁ => ReductionCostLe.mono
           (ReductionCostLe.bind (reductionCostLe_query (p.1 ^^^ y₁)) fun _ =>
            ReductionCostLe.pure _)
           (by dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]; exact ⟨by omega, by omega⟩))) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_stepCost (fun p => ?_)
    dsimp only [feistel3_red3]
    refine ReductionCostLe.mono
      (ReductionCostLe.bind reductionCostLe_get fun st =>
       ReductionCostLe.bind (c₁ := (⟨2, 2⟩ : ATCost)) (c₂ := (⟨7, 7⟩ : ATCost))
         (by
           cases RFTable.lookup st.1 p.2 with
           | some y₁ =>
             refine ReductionCostLe.mono (ReductionCostLe.pure _) ?_
             dsimp only [ResourceAlgebra.le, ResourceAlgebra.zero]; exact ⟨by omega, by omega⟩
           | none =>
             refine ReductionCostLe.mono
               (ReductionCostLe.bind (reductionCostLe_sample (BitVec n)) fun _ =>
                ReductionCostLe.pure _) ?_
             dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
             exact ⟨by omega, by omega⟩)
         (fun r₁ => ReductionCostLe.bind (c₁ := (⟨2, 2⟩ : ATCost)) (c₂ := (⟨5, 5⟩ : ATCost))
           (by
             cases RFTable.lookup st.2 (p.1 ^^^ r₁.1) with
             | some y₂ =>
               refine ReductionCostLe.mono (ReductionCostLe.pure _) ?_
               dsimp only [ResourceAlgebra.le, ResourceAlgebra.zero]; exact ⟨by omega, by omega⟩
             | none =>
               refine ReductionCostLe.mono
                 (ReductionCostLe.bind (reductionCostLe_sample (BitVec n)) fun _ =>
                  ReductionCostLe.pure _) ?_
               dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
               exact ⟨by omega, by omega⟩)
           (fun r₂ => ReductionCostLe.mono
             (ReductionCostLe.bind (reductionCostLe_set (r₁.2, r₂.2)) fun _ =>
              ReductionCostLe.bind (reductionCostLe_query (p.2 ^^^ r₂.1)) fun _ =>
              ReductionCostLe.pure _)
             (by dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]; exact ⟨by omega, by omega⟩)))) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩

/-- **Verified Submission 1A (Tight)**: Bellare–Rogaway deferred-`RF₁` tight 3-round Feistel proof
with weight `3` and statistical loss `q(q-1)/2^n + (q(q-1)/2)/2^(2n)`. -/
def feistelTightSubmission {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    SingleIndSubmission (feistelChallenge F q) where
  name           := "Feistel-3R Tight (BR)"
  family         := feistel3_prf_family F
  weightPos      := Nat.zero_lt_succ 2
  statLoss       :=
    ((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat)
  statLossNonneg := by
    have h1 := rat_div_nonneg (rat_natCast_nonneg (q * (q - 1))) (rat_natCast_nonneg (2 ^ n))
    have h2 := rat_div_nonneg (rat_natCast_nonneg (q * (q - 1) / 2)) (rat_natCast_nonneg (2 ^ n * 2 ^ n))
    grind
  soundness      := fun D hD => by
    have h := feistel3_prp_tight_security (evalOp := EmptyOpEval) F q D hD
    have hEq : ((feistel3_prf_family F).combine (Nat.zero_lt_succ 2)) = feistel3_prf_red (Op := EmptySpec) F := rfl
    have hW : ((feistel3_prf_family F).weight : Rat) = (3 : Rat) := rfl
    dsimp only [feistelChallenge, SecurePRF]
    rw [hEq, hW]
    grind
  initCost       := ⟨4, 4⟩
  stepCost       := ⟨10, 10⟩
  initCost_sound := feistel3_initCost_sound F
  stepCost_sound := feistel3_stepCost_sound F

/-- **Verified Submission 1B (Coarse)**: Coarse 3-round Feistel proof with the same weight-3
reduction and looser statistical loss `2q²/2^n + q²/2^(2n)`. -/
def feistelCoarseSubmission {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    SingleIndSubmission (feistelChallenge F q) where
  name           := "Feistel-3R Coarse"
  family         := feistel3_prf_family F
  weightPos      := Nat.zero_lt_succ 2
  statLoss       :=
    ((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    ((q * q : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat)
  statLossNonneg := by
    have h1 := rat_div_nonneg (rat_natCast_nonneg (2 * q * q)) (rat_natCast_nonneg (2 ^ n))
    have h2 := rat_div_nonneg (rat_natCast_nonneg (q * q)) (rat_natCast_nonneg (2 ^ n * 2 ^ n))
    grind
  soundness      := fun D hD => by
    have h := feistel3_prp_coarse_security (evalOp := EmptyOpEval) F q D hD
    have hEq : ((feistel3_prf_family F).combine (Nat.zero_lt_succ 2)) = feistel3_prf_red (Op := EmptySpec) F := rfl
    have hW : ((feistel3_prf_family F).weight : Rat) = (3 : Rat) := rfl
    dsimp only [feistelChallenge, SecurePRF]
    rw [hEq, hW]
    grind
  initCost       := ⟨4, 4⟩
  stepCost       := ⟨10, 10⟩
  initCost_sound := feistel3_initCost_sound F
  stepCost_sound := feistel3_stepCost_sound F

/-- **Leaderboard Theorem 1 (Strict Dominance)**: for every `q ≥ 1` and every `n`, the tight
Bellare–Rogaway Luby–Rackoff submission **strictly Pareto-dominates** the coarse submission! -/
theorem feistelLeaderboard_tight_dominates_coarse {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) (hq : 1 ≤ q) :
    (feistelTightSubmission F q).metrics.dominates (feistelCoarseSubmission F q).metrics = true := by
  have hlt : (feistelTightSubmission F q).metrics.statLoss <
      (feistelCoarseSubmission F q).metrics.statLoss := by
    have hdom := feistel3_tight_strictly_dominates_coarse (evalOp := EmptyOpEval) F q hq
    rw [feistel3_prp_tight_statLoss, feistel3_prp_coarse_statLoss] at hdom
    exact hdom
  have hle : (feistelTightSubmission F q).metrics.statLoss ≤
      (feistelCoarseSubmission F q).metrics.statLoss := Rat.le_of_lt hlt
  have hW : (feistelTightSubmission F q).metrics.weight =
      (feistelCoarseSubmission F q).metrics.weight := rfl
  have hAT : (feistelTightSubmission F q).metrics.totalOverheadAT =
      (feistelCoarseSubmission F q).metrics.totalOverheadAT := rfl
  unfold SubmissionMetrics.dominates
  rw [hW, hAT]
  simp [hle, hlt]

/-! ## 3. Live Leaderboard 2: ElGamal Multi-Message `IND-CPA-Pub` with Opaque `GroupOpSpec G` -/

/-- Typed primitive group operations billed honestly under the ElGamal leaderboard `CostModel`.
Every group multiplication and exponentiation goes through `.call (.op ...)`, preventing any
reduction from hiding algebraic work in pure Lean expressions. -/
inductive GroupOpIdx (G : Type) where
  /-- Group multiplication `a * b`. -/
  | mul (a b : G)
  /-- Group exponentiation `base ^ exp`. -/
  | pow (base : G) (exp : Nat)

/-- Oracle signature for opaque group operations over `G`. -/
def GroupOpSpec (G : Type) : OracleSpec (GroupOpIdx G) := fun _ => G

/-- Concrete semantics for `GroupOpSpec G` given a `FiniteCyclicGroup G` instance. -/
def evalGroupOp (G : Type) [grp : FiniteCyclicGroup G] : OpEval (GroupOpSpec G)
  | .mul a b      => grp.mul a b
  | .pow base exp => grp.pow base exp

/-- Opaque group multiplication call inside `ReductionComp (GroupOpSpec G)`. -/
def ReductionComp.groupMul {O_I S G : Type} {O : OracleSpec O_I} (a b : G) :
    ReductionComp (GroupOpSpec G) O S G :=
  ReductionComp.op (GroupOpIdx.mul a b)

/-- Opaque group exponentiation call inside `ReductionComp (GroupOpSpec G)`. -/
def ReductionComp.groupPow {O_I S G : Type} {O : OracleSpec O_I} (base : G) (exp : Nat) :
    ReductionComp (GroupOpSpec G) O S G :=
  ReductionComp.op (GroupOpIdx.pow base exp)

/-- Honest Bernstein–Lange `ATCost` model for cyclic-group reductions:
group exponentiation costs `⟨32, 64⟩`, multiplication `⟨4, 2⟩`, randomness `⟨2, 2⟩`,
and oracle / state accesses `⟨1, 1⟩`. -/
def groupATCostModel (G : Type) : CostModel (GroupOpIdx G) Unit ATCost where
  oracleCost _ := ⟨1, 1⟩
  randCost _   := ⟨2, 2⟩
  opCost
    | .mul _ _ => ⟨4, 2⟩
    | .pow _ _ => ⟨32, 64⟩
  readCost     := ⟨1, 1⟩
  writeCost    := ⟨1, 1⟩

/-- **Challenge 2**: Multi-message ElGamal `IND-CPA-Pub` from `DecisionalDH G` against `q`-query
adversaries under the honest opaque-`GroupOpSpec` `ATCost` model. -/
def elGamalChallenge (G : Type) [FiniteCyclicGroup G] (q : Nat) : SingleIndChallenge where
  title     := s!"ElGamal Multi-Message IND-CPA-Pub (|G|={FiniteCyclicGroup.order G}, q={q})"
  OpI       := GroupOpIdx G
  Op        := GroupOpSpec G
  evalOp    := evalGroupOp G
  I_target  := Unit ⊕ (G × G)
  O_target  := PubLoRSpec G G (G × G)
  target    := IndCpaPub (elGamal G)
  I_assump  := Unit
  O_assump  := DDHSpec G
  assump    := DecisionalDH G
  qBound    := q
  costModel := groupATCostModel G

/-! ### 3A. Opaque-`GroupOp` Tight Weight-2 Random-Self-Reducibility Reduction -/

/-- Opaque-`GroupOp` version of `ddhTightRerandRed`: bills every single one of its
`4 pow + 3 mul + 2 rand + 1 read` operations per encryption query via `.call (.op ...)`. -/
def ddhTightGroupOpRed (G : Type) [grp : FiniteCyclicGroup G] (b : Bool) :
    OracleReduction (GroupOpSpec G) (DDHSpec G) (PubLoRSpec G G (G × G)) where
  stateType := G × G × G
  initialState := AdversaryComp.query ()
  queries q :=
    match q with
    | .inl () =>
      ReductionComp.get.bind fun st =>
      Comp.pure st.1
    | .inr p =>
      ReductionComp.get.bind fun st =>
      (ReductionComp.sample (Fin grp.order)).bind fun u =>
      (ReductionComp.sample (Fin grp.order)).bind fun v =>
      (ReductionComp.groupPow st.2.1 u.val).bind fun p₁ =>
      (ReductionComp.groupPow grp.gen v.val).bind fun p₂ =>
      (ReductionComp.groupMul p₁ p₂).bind fun c₁ =>
      (ReductionComp.groupPow st.2.2 u.val).bind fun p₃ =>
      (ReductionComp.groupPow st.1 v.val).bind fun p₄ =>
      (ReductionComp.groupMul p₃ p₄).bind fun prod =>
      let m := if b then p.2 else p.1
      (ReductionComp.groupMul m prod).bind fun c₂ =>
      Comp.pure (c₁, c₂)

/-- Weight-2 opaque-`GroupOp` reduction family for Tight Random-Self-Reducibility ElGamal. -/
def ddhTightGroupOpFamily (G : Type) [FiniteCyclicGroup G] :
    ReductionFamily (GroupOpSpec G) (DDHSpec G) (PubLoRSpec G G (G × G)) :=
  ReductionFamily.append
    (ReductionFamily.single { red := ddhTightGroupOpRed G false, flip := false })
    (ReductionFamily.single { red := ddhTightGroupOpRed G true,  flip := true  })

/-- Standalone **zero-`Classical.choice`** opaque-`GroupOp` tight weight-2 DDH distinguisher. -/
def ddhTightGroupOpCombined (G : Type) [FiniteCyclicGroup G] :
    WinReduction (GroupOpSpec G) (DDHSpec G) (PubLoRSpec G G (G × G)) Bool Bool :=
  (ddhTightGroupOpFamily G).combine (Nat.zero_lt_succ 1)

#audit_constructive ddhTightGroupOpCombined

/-- By `.op` transparency of `evalReduction`, `ddhTightGroupOpRed G b` is **exact `ObsEq`**
(via the identity state abstraction!) to `ddhTightRerandRed G b` on any DDH oracle `o`. -/
private theorem ddhTightGroupOpRed_obsEq (G : Type) [grp : FiniteCyclicGroup G] (b : Bool)
    (o : OracleImpl (DDHSpec G)) :
    ObsEq
      ((ddhTightGroupOpRed G b).apply (evalGroupOp G) o)
      ((ddhTightRerandRed (Op := GroupOpSpec G) G b).apply (evalGroupOp G) o) := by
  obs_eq_by_abstraction (id : (G × G × G) × o.stateType → (G × G × G) × o.stateType)
  refine ⟨?_, ?_⟩
  · exact Dist.map_id _
  · intro query ⟨st, so⟩
    cases query with
    | inl u => cases u; rfl
    | inr p =>
      have hmid : ∀ d : Dist ((G × G) × ((G × G × G) × o.stateType)), d.map (mapSecond id) = d := by
        intro d
        have hf : mapSecond (α := G × G) (id : (G × G × G) × o.stateType → _) = id := by
          funext x; cases x; rfl
        rw [hf, Dist.map_id]
      exact hmid _

/-- Exact advantage equivalence between `ddhTightGroupOpCombined` and `ddh_elGamal_tight_indCpaPub_red`. -/
private theorem ddhTightGroupOp_unsignedAdvantage_eq (G : Type) [FiniteCyclicGroup G]
    (D : AdversaryComp (GroupOpSpec G) (PubLoRSpec G G (G × G)) Bool) :
    unsignedAdvantage (evalGroupOp G) ((ddhTightGroupOpCombined G).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) =
    unsignedAdvantage (evalGroupOp G)
      ((ddh_elGamal_tight_indCpaPub_red (Op := GroupOpSpec G) G).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) := by
  have hbranch : ∀ b : Bool,
      signedAdvantage (evalGroupOp G) ((ddhTightGroupOpRed G b).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) =
      signedAdvantage (evalGroupOp G)
        ((ddhTightRerandRed (Op := GroupOpSpec G) G b).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
    intro b
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction]
    unfold signedAdvantage
    rw [obsEq_probBool_eq (ddhTightGroupOpRed_obsEq G b (ddhRealOracle G)) (evalGroupOp G) D,
      obsEq_probBool_eq (ddhTightGroupOpRed_obsEq G b (ddhIdealOracle G)) (evalGroupOp G) D]
  have hL := signedAdvantage_reductionFamily_combine (evalGroupOp G)
    (ddhTightGroupOpFamily G) (Nat.zero_lt_succ 1) D (ddhRealOracle G) (ddhIdealOracle G)
  have hR := signedAdvantage_reductionFamily_combine (evalGroupOp G)
    (ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec G) G) (Nat.zero_lt_succ 1) D
    (ddhRealOracle G) (ddhIdealOracle G)
  have hSum :
      sumRat ((List.finRange (ddhTightGroupOpFamily G).weight).map fun idx =>
        signedAdvantage (evalGroupOp G) (((ddhTightGroupOpFamily G).select idx).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G)) =
      sumRat ((List.finRange (ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec G) G).weight).map fun idx =>
        signedAdvantage (evalGroupOp G)
          (((ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec G) G).select idx).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G)) := by
    dsimp only [ddhTightGroupOpFamily, ddh_elGamal_tight_indCpaPub_family, ReductionFamily.weight,
      ReductionFamily.select]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      sumRat_cons, sumRat_nil, Fin.val_zero, Fin.val_succ, Nat.zero_lt_one,
      ↓reduceDIte, Nat.lt_irrefl,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true]
    rw [hbranch false, hbranch true]
  have hW : (2 : Rat) * signedAdvantage (evalGroupOp G) ((ddhTightGroupOpCombined G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) =
      (2 : Rat) * signedAdvantage (evalGroupOp G)
        ((ddh_elGamal_tight_indCpaPub_red (Op := GroupOpSpec G) G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
    change ((ddhTightGroupOpFamily G).weight : Rat) *
        signedAdvantage (evalGroupOp G) (((ddhTightGroupOpFamily G).combine (Nat.zero_lt_succ 1)).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G) =
      ((ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec G) G).weight : Rat) *
        signedAdvantage (evalGroupOp G)
          (((ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec G) G).combine (Nat.zero_lt_succ 1)).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G)
    rw [hL, hR, hSum]
  unfold unsignedAdvantage
  have hs : signedAdvantage (evalGroupOp G) ((ddhTightGroupOpCombined G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) =
      signedAdvantage (evalGroupOp G)
        ((ddh_elGamal_tight_indCpaPub_red (Op := GroupOpSpec G) G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by grind
  rw [hs]

private theorem ddhTightGroupOp_initCost_sound (G : Type) [FiniteCyclicGroup G] :
    ∀ idx : Fin (ddhTightGroupOpFamily G).weight,
      AdversaryCostLe (groupATCostModel G) ⟨1, 1⟩
        ((ddhTightGroupOpFamily G).select idx).red.initialState := by
  have h1 : ∀ b : Bool,
      AdversaryCostLe (groupATCostModel G) ⟨1, 1⟩ (ddhTightGroupOpRed G b).initialState := fun b => by
    dsimp only [ddhTightGroupOpRed]
    exact adversaryCostLe_query ()
  exact reductionFamily_append_initCost
    (reductionFamily_single_initCost (h1 false))
    (reductionFamily_single_initCost (h1 true))

private theorem ddhTightGroupOp_stepCost_sound (G : Type) [grp : FiniteCyclicGroup G] :
    ∀ (idx : Fin (ddhTightGroupOpFamily G).weight) q₂,
      ReductionCostLe (groupATCostModel G) ⟨145, 267⟩
        (((ddhTightGroupOpFamily G).select idx).red.queries q₂) := by
  have h1 : ∀ (b : Bool) q₂,
      ReductionCostLe (groupATCostModel G) ⟨145, 267⟩ ((ddhTightGroupOpRed G b).queries q₂) := by
    intro b q₂
    cases q₂ with
    | inl u =>
      dsimp only [ddhTightGroupOpRed]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind reductionCostLe_get fun _ => ReductionCostLe.pure _) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
    | inr p =>
      dsimp only [ddhTightGroupOpRed, ReductionComp.groupPow, ReductionComp.groupMul]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind reductionCostLe_get fun st =>
         ReductionCostLe.bind (reductionCostLe_sample (Fin grp.order)) fun u =>
         ReductionCostLe.bind (reductionCostLe_sample (Fin grp.order)) fun v =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow st.2.1 u.val)) fun p₁ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow grp.gen v.val)) fun p₂ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul p₁ p₂)) fun c₁ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow st.2.2 u.val)) fun p₃ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow st.1 v.val)) fun p₄ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul p₃ p₄)) fun prod =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul (if b then p.2 else p.1) prod)) fun c₂ =>
         ReductionCostLe.pure (c₁, c₂)) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
  exact reductionFamily_append_stepCost
    (reductionFamily_single_stepCost (h1 false))
    (reductionFamily_single_stepCost (h1 true))

/-- **Verified Submission 2B (Tight)**: Weight-`2` random-self-reducibility ElGamal `IND-CPA-Pub`
submission with `statLoss = 1 / |G|`, `initCost = ⟨1, 1⟩`, and `stepCost = ⟨145, 267⟩`
(`4 pow + 3 mul + 2 rand + 1 read` per query). -/
def elGamalTightSubmission (G : Type) [grp : PrimeOrderCyclicGroup G] (q : Nat) :
    SingleIndSubmission (elGamalChallenge G q) where
  name           := "ElGamal Tight (RSR)"
  family         := ddhTightGroupOpFamily G
  weightPos      := Nat.zero_lt_succ 1
  statLoss       := (1 : Rat) / (grp.order : Rat)
  statLossNonneg := rat_div_nonneg (by grind) (rat_natCast_nonneg grp.order)
  soundness      := fun D _ => by
    have h := ddh_elGamal_tight_indCpaPub_security (evalOp := evalGroupOp G) G D
    have heq := ddhTightGroupOp_unsignedAdvantage_eq G D
    have hW : ((ddhTightGroupOpFamily G).weight : Rat) = (2 : Rat) := rfl
    dsimp only [elGamalChallenge, IndCpaPub, DecisionalDH]
    rw [hW]
    change unsignedAdvantage (evalGroupOp G) D _ _ ≤
      (2 : Rat) * unsignedAdvantage (evalGroupOp G) ((ddhTightGroupOpCombined G).applyToAdversary D) _ _ +
      (1 : Rat) / (grp.order : Rat)
    rw [heq]
    exact h
  initCost       := ⟨1, 1⟩
  stepCost       := ⟨145, 267⟩
  initCost_sound := ddhTightGroupOp_initCost_sound G
  stepCost_sound := ddhTightGroupOp_stepCost_sound G

/-! ### 3B. Opaque-`GroupOp` Hybrid Weight-`2q` Reduction -/

/-- Opaque-`GroupOp` single-stage hybrid reduction for query `i : Fin q` and orientation `b : Bool`:
- On `cnt < i`: encrypts `p.2` with fresh `r` (`2 pow + 1 mul + 1 rand + 1 oracle + 1 read + 1 write`),
- On `cnt = i`: embeds the DDH challenge `(g^b, m_b * g^z)` (`1 mul + 1 oracle + 1 read + 1 write`),
- On `cnt > i`: encrypts `p.1` with fresh `r` (`2 pow + 1 mul + 1 rand + 1 oracle + 1 read + 1 write`).
Total worst-case per-query cost is `⟨73, 135⟩` — nearly half the cost of `ddhTightGroupOpRed`! -/
def ddhHybridGroupOpStepRed (G : Type) [grp : FiniteCyclicGroup G] (q : Nat) (i : Fin q) (b : Bool) :
    OracleReduction (GroupOpSpec G) (DDHSpec G) (PubLoRSpec G G (G × G)) where
  stateType := Nat
  initialState := Comp.pure 0
  queries query :=
    match query with
    | .inl () =>
      (ReductionComp.query ()).bind fun t => Comp.pure t.1
    | .inr p =>
      ReductionComp.get.bind fun cnt =>
      (ReductionComp.set (cnt + 1)).bind fun _ =>
      (ReductionComp.query ()).bind fun t =>
      if cnt < i.val then
        (ReductionComp.sample (Fin grp.order)).bind fun r =>
        (ReductionComp.groupPow grp.gen r.val).bind fun c₁ =>
        (ReductionComp.groupPow t.1 r.val).bind fun shared =>
        (ReductionComp.groupMul p.2 shared).bind fun c₂ =>
        Comp.pure (c₁, c₂)
      else if cnt = i.val then
        let m := if b then p.2 else p.1
        (ReductionComp.groupMul m t.2.2).bind fun c₂ =>
        Comp.pure (t.2.1, c₂)
      else
        (ReductionComp.sample (Fin grp.order)).bind fun r =>
        (ReductionComp.groupPow grp.gen r.val).bind fun c₁ =>
        (ReductionComp.groupPow t.1 r.val).bind fun shared =>
        (ReductionComp.groupMul p.1 shared).bind fun c₂ =>
        Comp.pure (c₁, c₂)

/-- Weight-`2 * q` opaque-`GroupOp` hybrid reduction family for ElGamal `IND-CPA-Pub`. -/
def ddhHybridGroupOpFamily (G : Type) [FiniteCyclicGroup G] (q : Nat) :
    ReductionFamily (GroupOpSpec G) (DDHSpec G) (PubLoRSpec G G (G × G)) :=
  ReductionFamily.family q fun i =>
    ReductionFamily.append
      (ReductionFamily.single { red := ddhHybridGroupOpStepRed G q i false, flip := false })
      (ReductionFamily.single { red := ddhHybridGroupOpStepRed G q i true,  flip := true  })

/-- Weight of `ddhHybridGroupOpFamily G q` is `2 * q`. -/
theorem ddhHybridGroupOpFamily_weight (G : Type) [FiniteCyclicGroup G] (q : Nat) :
    (ddhHybridGroupOpFamily G q).weight = 2 * q := by
  have hsum : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => 2) = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp only [ReductionFamily.sumFinNat, ih]; omega
  exact hsum q

/-- Choice-free proof that `0 < (ddhHybridGroupOpFamily G q).weight` whenever `0 < q`. -/
private theorem ddhHybridGroupOpFamily_weightPos (G : Type) [FiniteCyclicGroup G]
    (q : Nat) (hq : 0 < q) : 0 < (ddhHybridGroupOpFamily G q).weight := by
  rw [ddhHybridGroupOpFamily_weight]
  exact Nat.mul_pos (Nat.zero_lt_succ 1) hq

/-- Standalone **zero-`Classical.choice`** opaque-`GroupOp` hybrid weight-`2q` DDH distinguisher. -/
def ddhHybridGroupOpCombined (G : Type) [FiniteCyclicGroup G] (q : Nat) (hq : 0 < q) :
    WinReduction (GroupOpSpec G) (DDHSpec G) (PubLoRSpec G G (G × G)) Bool Bool :=
  (ddhHybridGroupOpFamily G q).combine (ddhHybridGroupOpFamily_weightPos G q hq)

#audit_constructive ddhHybridGroupOpCombined

/-- Key equivalence: on any stateless DDH triple oracle `o` (covering both `ddhRealOracle G` and
`ddhIdealOracle G`), `ddhHybridGroupOpStepRed G q i b` is **exact `ObsEq`** to the 3-stage
nested oracle application `otsToIndCpaPubStepRed ◇ pubLorProjectRed ◇ ddhToElGamalRed ◇ o`! -/
private theorem ddhHybridGroupOpStepRed_obsEq_nested (G : Type) [grp : FiniteCyclicGroup G]
    (q : Nat) (i : Fin q) (b : Bool) (initDist : Dist (G × G × G)) :
    let o : OracleImpl (DDHSpec G) :=
      { stateType := G × G × G, initialState := initDist, queries := fun _ st => Dist.pure (st, st) }
    ObsEq
      ((ddhHybridGroupOpStepRed G q i b).apply (evalGroupOp G) o)
      ((otsToIndCpaPubStepRed (Op := GroupOpSpec G) (elGamal G) q i).apply (evalGroupOp G)
        ((pubLorProjectRed (Op := GroupOpSpec G) G G (G × G) b).apply (evalGroupOp G)
          ((ddhToElGamalRed (Op := GroupOpSpec G) G).apply (evalGroupOp G) o))) := by
  intro o
  obs_eq_by_abstraction (fun st : Nat × (G × G × G) => (st.1, ((), (decide (i.val < st.1), st.2))))
  refine ⟨?_, ?_⟩
  · simp only [OracleReduction.apply, ddhHybridGroupOpStepRed, otsToIndCpaPubStepRed,
      pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed,
      OracleReduction.evalAdversaryState, Dist.map_bind, Dist.map_pure,
      Nat.not_lt_zero, decide_false, o]
    rfl
  · intro query st
    dsimp only [OracleReduction.apply, ddhHybridGroupOpStepRed, o] at st
    rcases st with ⟨cnt, t⟩
    change ((((ddhHybridGroupOpStepRed G q i b).apply (evalGroupOp G) o).queries query (cnt, t)).map
        (mapSecond fun st : Nat × (G × G × G) => (st.1, ((), (decide (i.val < st.1), st.2))))) =
      ((otsToIndCpaPubStepRed (Op := GroupOpSpec G) (elGamal G) q i).apply (evalGroupOp G)
        ((pubLorProjectRed (Op := GroupOpSpec G) G G (G × G) b).apply (evalGroupOp G)
          ((ddhToElGamalRed (Op := GroupOpSpec G) G).apply (evalGroupOp G) o))).queries query
        (cnt, ((), (decide (i.val < cnt), t)))
    cases query with
    | inl u => cases u; rfl
    | inr p =>
      by_cases hlt : cnt < i.val
      · have hdec1 : decide (i.val < cnt) = false := by simp; omega
        have hdec2 : decide (i.val < cnt + 1) = false := by simp; omega
        simp only [OracleReduction.apply, ddhHybridGroupOpStepRed, otsToIndCpaPubStepRed,
          pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed, elGamal,
          ReductionComp.get, ReductionComp.set, ReductionComp.query, ReductionComp.sample,
          ReductionComp.groupPow, ReductionComp.groupMul, ReductionComp.op,
          Comp.query, Comp.bind, OracleReduction.evalReduction, evalGroupOp,
          hlt, ↓reduceIte, Dist.pure_bind, Dist.map_bind, Dist.map_pure, o]
        apply congrArg (Dist.bind (Dist.uniformFin (ComputableSample.card (Fin grp.order)) (ComputableSample.card_pos)))
        funext r
        dsimp only [mapSecond]
        rw [hdec1, hdec2]
      · by_cases heq : cnt = i.val
        · subst heq
          have hdec2 : decide (i.val < i.val + 1) = true := by simp
          simp only [OracleReduction.apply, ddhHybridGroupOpStepRed, otsToIndCpaPubStepRed,
            pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed, elGamal,
            ReductionComp.get, ReductionComp.set, ReductionComp.query, ReductionComp.sample,
            ReductionComp.groupPow, ReductionComp.groupMul, ReductionComp.op,
            Comp.query, Comp.bind, OracleReduction.evalReduction, evalGroupOp,
            hlt, ↓reduceIte, decide_false, Bool.false_eq_true, Dist.pure_bind, Dist.map_pure, o]
          dsimp only [mapSecond]
          rw [hdec2]
        · have hdec1 : decide (i.val < cnt) = true := by simp; omega
          have hdec2 : decide (i.val < cnt + 1) = true := by simp; omega
          simp only [OracleReduction.apply, ddhHybridGroupOpStepRed, otsToIndCpaPubStepRed,
            pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed, elGamal,
            ReductionComp.get, ReductionComp.set, ReductionComp.query, ReductionComp.sample,
            ReductionComp.groupPow, ReductionComp.groupMul, ReductionComp.op,
            Comp.query, Comp.bind, OracleReduction.evalReduction, evalGroupOp,
            hlt, heq, ↓reduceIte, Dist.pure_bind, Dist.map_bind, Dist.map_pure, o]
          apply congrArg (Dist.bind (Dist.uniformFin (ComputableSample.card (Fin grp.order)) (ComputableSample.card_pos)))
          funext r
          dsimp only [mapSecond]
          rw [hdec1, hdec2]

/-- Exact advantage equivalence between `ddhHybridGroupOpCombined` and `ddh_elGamal_indCpaPub_red`. -/
private theorem ddhHybridGroupOp_unsignedAdvantage_eq (G : Type) [FiniteCyclicGroup G]
    (q : Nat) (hq : 0 < q)
    (D : AdversaryComp (GroupOpSpec G) (PubLoRSpec G G (G × G)) Bool) :
    unsignedAdvantage (evalGroupOp G) ((ddhHybridGroupOpCombined G q hq).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) =
    unsignedAdvantage (evalGroupOp G)
      ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec G) G q hq).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) := by
  have hstep : ∀ (i : Fin q) (b : Bool),
      signedAdvantage (evalGroupOp G) ((ddhHybridGroupOpStepRed G q i b).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) =
      signedAdvantage (evalGroupOp G)
        ((ddhToElGamalRed (Op := GroupOpSpec G) G).applyToAdversary
          ((pubLorProjectRed (Op := GroupOpSpec G) G G (G × G) b).applyToAdversary
            ((otsToIndCpaPubStepRed (Op := GroupOpSpec G) (elGamal G) q i).applyToAdversary D)))
        (ddhRealOracle G) (ddhIdealOracle G) := by
    intro i b
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction,
      ← signedAdvantage_reduction, ← signedAdvantage_reduction]
    have hR : Dist.probBool (AdversaryComp.run (evalGroupOp G) D
          ((ddhHybridGroupOpStepRed G q i b).apply (evalGroupOp G) (ddhRealOracle G))) =
        Dist.probBool (AdversaryComp.run (evalGroupOp G) D
          ((otsToIndCpaPubStepRed (Op := GroupOpSpec G) (elGamal G) q i).apply (evalGroupOp G)
            ((pubLorProjectRed (Op := GroupOpSpec G) G G (G × G) b).apply (evalGroupOp G)
              ((ddhToElGamalRed (Op := GroupOpSpec G) G).apply (evalGroupOp G) (ddhRealOracle G))))) :=
      obsEq_probBool_eq (ddhHybridGroupOpStepRed_obsEq_nested G q i b (ddhRealOracle G).initialState)
        (evalGroupOp G) D
    have hI : Dist.probBool (AdversaryComp.run (evalGroupOp G) D
          ((ddhHybridGroupOpStepRed G q i b).apply (evalGroupOp G) (ddhIdealOracle G))) =
        Dist.probBool (AdversaryComp.run (evalGroupOp G) D
          ((otsToIndCpaPubStepRed (Op := GroupOpSpec G) (elGamal G) q i).apply (evalGroupOp G)
            ((pubLorProjectRed (Op := GroupOpSpec G) G G (G × G) b).apply (evalGroupOp G)
              ((ddhToElGamalRed (Op := GroupOpSpec G) G).apply (evalGroupOp G) (ddhIdealOracle G))))) :=
      obsEq_probBool_eq (ddhHybridGroupOpStepRed_obsEq_nested G q i b (ddhIdealOracle G).initialState)
        (evalGroupOp G) D
    unfold signedAdvantage
    rw [hR, hI]
  have hWA : reductionFamilyWeightedAdvantage (evalGroupOp G) (ddhHybridGroupOpFamily G q) D
        (ddhRealOracle G) (ddhIdealOracle G) =
      reductionFamilyWeightedAdvantage (evalGroupOp G)
        (ddh_elGamal_indCpaPub_family (Op := GroupOpSpec G) G q) D
        (ddhRealOracle G) (ddhIdealOracle G) := by
    simp only [ddhHybridGroupOpFamily, ddh_elGamal_indCpaPub_family,
      reductionFamilyWeightedAdvantage_family]
    apply sumRat_congr
    intro i _
    simp only [reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_append,
      reductionFamilyWeightedAdvantage_flip, reductionFamilyWeightedAdvantage_single,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true]
    rw [hstep i false, hstep i true]
  have hL := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp G)
    (ddhHybridGroupOpFamily G q) (ddhHybridGroupOpFamily_weightPos G q hq) D
    (ddhRealOracle G) (ddhIdealOracle G)
  have hR := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp G)
    (ddh_elGamal_indCpaPub_family (Op := GroupOpSpec G) G q)
    (by rw [ddh_elGamal_indCpaPub_family_weight]; omega) D
    (ddhRealOracle G) (ddhIdealOracle G)
  have hWL : ((ddhHybridGroupOpFamily G q).weight : Rat) = ((2 * q : Nat) : Rat) := by
    rw [ddhHybridGroupOpFamily_weight]
  have hWR : ((ddh_elGamal_indCpaPub_family (Op := GroupOpSpec G) G q).weight : Rat) = ((2 * q : Nat) : Rat) := by
    rw [ddh_elGamal_indCpaPub_family_weight]
  have hEqAbs : ((2 * q : Nat) : Rat) *
        unsignedAdvantage (evalGroupOp G) ((ddhHybridGroupOpCombined G q hq).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G) =
      ((2 * q : Nat) : Rat) *
        unsignedAdvantage (evalGroupOp G)
          ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec G) G q hq).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G) := by
    calc
      ((2 * q : Nat) : Rat) *
          unsignedAdvantage (evalGroupOp G) ((ddhHybridGroupOpCombined G q hq).applyToAdversary D)
            (ddhRealOracle G) (ddhIdealOracle G)
        = ((ddhHybridGroupOpFamily G q).weight : Rat) *
          unsignedAdvantage (evalGroupOp G)
            (((ddhHybridGroupOpFamily G q).combine (ddhHybridGroupOpFamily_weightPos G q hq)).applyToAdversary D)
            (ddhRealOracle G) (ddhIdealOracle G) := by rw [hWL]; rfl
      _ = (reductionFamilyWeightedAdvantage (evalGroupOp G) (ddhHybridGroupOpFamily G q) D
            (ddhRealOracle G) (ddhIdealOracle G)).abs := hL.symm
      _ = (reductionFamilyWeightedAdvantage (evalGroupOp G)
            (ddh_elGamal_indCpaPub_family (Op := GroupOpSpec G) G q) D
            (ddhRealOracle G) (ddhIdealOracle G)).abs := by rw [hWA]
      _ = ((ddh_elGamal_indCpaPub_family (Op := GroupOpSpec G) G q).weight : Rat) *
          unsignedAdvantage (evalGroupOp G)
            ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec G) G q hq).applyToAdversary D)
            (ddhRealOracle G) (ddhIdealOracle G) := hR
      _ = ((2 * q : Nat) : Rat) *
          unsignedAdvantage (evalGroupOp G)
            ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec G) G q hq).applyToAdversary D)
            (ddhRealOracle G) (ddhIdealOracle G) := by rw [hWR]
  have hne : ((2 * q : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.mul_pos (Nat.zero_lt_succ 1) hq)
  grind

private theorem ddhHybridGroupOp_initCost_sound (G : Type) [FiniteCyclicGroup G] (q : Nat) :
    ∀ idx : Fin (ddhHybridGroupOpFamily G q).weight,
      AdversaryCostLe (groupATCostModel G) ⟨0, 0⟩
        ((ddhHybridGroupOpFamily G q).select idx).red.initialState := by
  have h1 : ∀ (i : Fin q) (b : Bool),
      AdversaryCostLe (groupATCostModel G) ⟨0, 0⟩ (ddhHybridGroupOpStepRed G q i b).initialState :=
    fun _ _ => by
      dsimp only [ddhHybridGroupOpStepRed]
      exact AdversaryCostLe.pure 0
  refine reductionFamily_family_initCost (fun i => ?_)
  exact reductionFamily_append_initCost
    (reductionFamily_single_initCost (h1 i false))
    (reductionFamily_single_initCost (h1 i true))

private theorem ddhHybridGroupOp_stepCost_sound (G : Type) [grp : FiniteCyclicGroup G] (q : Nat) :
    ∀ (idx : Fin (ddhHybridGroupOpFamily G q).weight) q₂,
      ReductionCostLe (groupATCostModel G) ⟨73, 135⟩
        (((ddhHybridGroupOpFamily G q).select idx).red.queries q₂) := by
  have hstep : ∀ (i : Fin q) (b : Bool) q₂,
      ReductionCostLe (groupATCostModel G) ⟨73, 135⟩ ((ddhHybridGroupOpStepRed G q i b).queries q₂) := by
    intro i b q₂
    cases q₂ with
    | inl u =>
      dsimp only [ddhHybridGroupOpStepRed]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind (reductionCostLe_query ()) fun _ => ReductionCostLe.pure _) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
    | inr p =>
      dsimp only [ddhHybridGroupOpStepRed, ReductionComp.groupPow, ReductionComp.groupMul]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind reductionCostLe_get fun cnt =>
         ReductionCostLe.bind (reductionCostLe_set (cnt + 1)) fun _ =>
         ReductionCostLe.bind (reductionCostLe_query ()) fun t =>
         (by
           by_cases hlt : cnt < i.val
           · simp only [hlt, ↓reduceIte]
             refine ReductionCostLe.mono
               (ReductionCostLe.bind (reductionCostLe_sample (Fin grp.order)) fun r =>
                ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow grp.gen r.val)) fun c₁ =>
                ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow t.1 r.val)) fun shared =>
                ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul p.2 shared)) fun c₂ =>
                ReductionCostLe.pure (c₁, c₂)) ?_
             dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
             exact ⟨by omega, by omega⟩
           · simp only [hlt, ↓reduceIte]
             by_cases heq : cnt = i.val
             · simp only [heq, ↓reduceIte]
               refine ReductionCostLe.mono
                 (ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul (if b then p.2 else p.1) t.2.2)) fun c₂ =>
                  ReductionCostLe.pure (t.2.1, c₂)) ?_
               dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
               exact ⟨by omega, by omega⟩
             · simp only [heq, ↓reduceIte]
               refine ReductionCostLe.mono
                 (ReductionCostLe.bind (reductionCostLe_sample (Fin grp.order)) fun r =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow grp.gen r.val)) fun c₁ =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow t.1 r.val)) fun shared =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul p.1 shared)) fun c₂ =>
                  ReductionCostLe.pure (c₁, c₂)) ?_
               dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
               exact ⟨by omega, by omega⟩
           : ReductionCostLe (groupATCostModel G) ⟨70, 132⟩ _)) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
  refine reductionFamily_family_stepCost (fun i => ?_)
  exact reductionFamily_append_stepCost
    (reductionFamily_single_stepCost (hstep i false))
    (reductionFamily_single_stepCost (hstep i true))

/-- **Verified Submission 2A (Hybrid)**: Weight-`2q` compositional hybrid ElGamal `IND-CPA-Pub`
submission with `statLoss = 0`, `initCost = ⟨0, 0⟩`, and `stepCost = ⟨73, 135⟩`
(`2 pow + 1 mul + 1 rand + 1 oracle + 1 read + 1 write` per query). -/
def elGamalHybridSubmission (G : Type) [FiniteCyclicGroup G] (q : Nat) (hq : 0 < q) :
    SingleIndSubmission (elGamalChallenge G q) where
  name           := "ElGamal Hybrid (2q)"
  family         := ddhHybridGroupOpFamily G q
  weightPos      := ddhHybridGroupOpFamily_weightPos G q hq
  statLoss       := 0
  statLossNonneg := by grind
  soundness      := fun D hD => by
    have h := ddh_elGamal_indCpaPub_security (evalOp := evalGroupOp G) G q hq D hD
    have heq := ddhHybridGroupOp_unsignedAdvantage_eq G q hq D
    have hW : ((ddhHybridGroupOpFamily G q).weight : Rat) = ((2 * q : Nat) : Rat) := by
      rw [ddhHybridGroupOpFamily_weight]
    dsimp only [elGamalChallenge, IndCpaPub, DecisionalDH]
    rw [hW]
    change unsignedAdvantage (evalGroupOp G) D _ _ ≤
      ((2 * q : Nat) : Rat) *
        unsignedAdvantage (evalGroupOp G) ((ddhHybridGroupOpCombined G q hq).applyToAdversary D) _ _ + 0
    rw [heq, Rat.add_zero]
    exact h
  initCost       := ⟨0, 0⟩
  stepCost       := ⟨73, 135⟩
  initCost_sound := ddhHybridGroupOp_initCost_sound G q
  stepCost_sound := ddhHybridGroupOp_stepCost_sound G q

/-- **Leaderboard Theorem 2 (Genuine Machine-Checked Pareto Frontier)**:
for every `PrimeOrderCyclicGroup G` and every `q ≥ 2`, **neither** the Hybrid weight-`2q`
submission nor the Tight weight-`2` submission Pareto-dominates the other:
- Hybrid has strictly smaller `statLoss` (`0 < 1/|G|`) and strictly smaller `totalOverheadAT`
  (`⟨2 + 73q, 2 + 135q⟩ < ⟨3 + 145q, 3 + 267q⟩`),
- Tight has strictly smaller tightness `weight` (`2 < 2q`).
Both submissions are therefore Pareto-optimal! -/
theorem elGamalLeaderboard_pareto_frontier (G : Type) [grp : PrimeOrderCyclicGroup G]
    (q : Nat) (hq : 2 ≤ q) :
    let mHybrid := (elGamalHybridSubmission G q (by omega)).metrics
    let mTight  := (elGamalTightSubmission G q).metrics
    mHybrid.dominates mTight = false ∧
    mTight.dominates mHybrid = false ∧
    mHybrid.isParetoOptimal [mHybrid, mTight] = true ∧
    mTight.isParetoOptimal [mHybrid, mTight] = true := by
  intro mHybrid mTight
  have hWh : mHybrid.weight = 2 * q := ddhHybridGroupOpFamily_weight G q
  have hWt : mTight.weight = 2 := rfl
  have hSh : mHybrid.statLoss = 0 := rfl
  have hSt : mTight.statLoss = (1 : Rat) / (grp.order : Rat) := rfl
  have hStPos : (0 : Rat) < (1 : Rat) / (grp.order : Rat) := by
    have hordPos : (0 : Rat) < (grp.order : Rat) := by
      have hne := rat_natCast_ne_zero grp.order_pos
      have hnn := rat_natCast_nonneg grp.order
      grind
    rw [Rat.div_def]
    have hinv : (0 : Rat) < ((grp.order : Rat))⁻¹ := by
      have hnn := rat_inv_nonneg (Rat.le_of_lt hordPos)
      have hne0 : ((grp.order : Rat))⁻¹ ≠ 0 := by
        intro hz
        have h1 : (grp.order : Rat) * ((grp.order : Rat))⁻¹ = 1 :=
          Rat.mul_inv_cancel _ (by grind)
        rw [hz] at h1; grind
      grind
    exact Rat.mul_pos (by grind) hinv
  have hNotHT : mHybrid.dominates mTight = false := by
    unfold SubmissionMetrics.dominates
    have hnotLe : ¬ (mHybrid.weight ≤ mTight.weight) := by rw [hWh, hWt]; omega
    simp [hnotLe]
  have hNotTH : mTight.dominates mHybrid = false := by
    unfold SubmissionMetrics.dominates
    have hnotLe : ¬ (mTight.statLoss ≤ mHybrid.statLoss) := by
      rw [hSh, hSt]; grind
    simp [hnotLe]
  have hRefl : ∀ m : SubmissionMetrics, m.dominates m = false := fun m => by
    unfold SubmissionMetrics.dominates
    simp [Nat.lt_irrefl, Rat.lt_irrefl]
  refine ⟨hNotHT, hNotTH, ?_, ?_⟩
  · simp [SubmissionMetrics.isParetoOptimal, hRefl, hNotTH]
  · simp [SubmissionMetrics.isParetoOptimal, hRefl, hNotHT]

end ConstructiveCrypto
