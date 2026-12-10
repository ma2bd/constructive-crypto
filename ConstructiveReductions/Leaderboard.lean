import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Examples.Proofs.DDHImpliesElGamalIndCPAPub
import ConstructiveReductions.Examples.Showcases.LubyRackoffFeistel
import ConstructiveReductions.Examples.Showcases.ElGamalTightIndCpaPub

/-!
# Verified Constructive Proof Leaderboards (`ConstructiveReductions.Leaderboard`)

Turns constructive cryptography into a **kernel-verified, cheat-proof competitive benchmark**:

- A `ParametricIndChallenge` enforces **type-level parametricity** by separating:
  1. The **opaque reduction context (`Ctx`)** visible to the reduction program — carrying *only*
     abstract carrier types, sizes, generators, and typed `.op` interfaces (`Op ctx`), with
     **zero** access to concrete algebraic functions (`mul`, `pow`, `F.eval`, etc.), and
  2. The **semantic instantiation (`Inst`, with `toCtx : Inst → Ctx`)** visible *only* to the
     soundness proof — supplying concrete algebraic instances (`PrimeOrderCyclicGroup G`,
     `PRF Key (BitVec n) (BitVec n)`) and the concrete operation evaluator `evalOp inst`.
- Because a `ParametricIndSubmission ch` must provide a reduction family
  `family : (ctx : ch.Ctx) → ReductionFamily (ch.Op ctx) (ch.O_assump ctx) (ch.O_target ctx)`
  polymorphic over the opaque context `ctx`, **Lean's type system physically prevents** any
  reduction from hiding group operations or PRF evaluations inside `Comp.pure`: every primitive
  operation *must* go through `.call (.op ...)` and be billed honestly under `ch.costModel ctx`!
- Instantiating a `ParametricIndSubmission` at any concrete `inst : ch.Inst` yields a
  `SingleIndSubmission (ch.instantiate inst)` and `SubmissionMetrics`, supporting strict Pareto
  dominance (`SubmissionMetrics.dominates`), Pareto frontiers (`paretoFrontier`), the
  **Bernstein–Lange Cost/Advantage Ratio** (`SubmissionMetrics.blCostRatio`), and formatted ASCII
  leaderboards (`renderLeaderboard`).

Includes two live, type-enforced parametric leaderboards:
1. **3-Round Luby–Rackoff Feistel (`PRF → PRP`)** over opaque `PRFHandle n` + `PRFOpSpec Key n`:
   every local `F_k(x)` call in rounds 1–2 is billed honestly (`stepCost = ⟨13, 13⟩`), and
   `feistelTightParamSubmission` **strictly dominates** `feistelCoarseParamSubmission` for all
   `q ≥ 1` (`feistelLeaderboard_tight_dominates_coarse`).
2. **ElGamal Multi-Message `IND-CPA-Pub` (`DDH → IND-CPA-Pub`)** over opaque `GroupHandle` +
   `GroupOpSpec G`: reductions never receive `FiniteCyclicGroup G` (no `mul`/`pow`/`inv`/`log`
   in scope!). `elGamalHybridParamSubmission` (weight `2q`, `δ = 0`, `stepCost = ⟨73, 135⟩`) and
   `elGamalTightParamSubmission` (weight `2`, `δ = 1/|G|`, `stepCost = ⟨145, 267⟩`) form a
   **machine-checked Pareto frontier** for all `q ≥ 2` (`elGamalLeaderboard_pareto_frontier`).
-/

namespace ConstructiveReductions

open ConstructiveReductions.Examples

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

/-- A concrete instantiated single-assumption indistinguishability challenge at a fixed primitive
instance and `ATCost` model. Produced by instantiating a cheat-proof `ParametricIndChallenge`. -/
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

/-- A **kernel-verified** constructive proof submission to a concrete `SingleIndChallenge`. -/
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

/-- A **type-enforced parametric benchmark challenge** that closes the `Comp.pure` cost-dodging
loophole completely:
- Reduction programs only receive an opaque handle `ctx : Ctx` (no concrete algebraic operations
  in scope!) and must invoke primitive operations exclusively via `.call (.op ...)` in `Op ctx`.
- Semantic soundness proofs quantify over concrete algebraic instances `inst : Inst` (projected
  to `toCtx inst : Ctx`) where `evalOp inst` supplies the real operation semantics. -/
structure ParametricIndChallenge where
  /-- Human-readable challenge title parameterized by a concrete instance. -/
  title : String
  /-- Opaque reduction-side context (carrier types, sizes, generators — NO primitive implementations). -/
  Ctx : Type 1
  /-- Semantic instantiation type (supplies concrete algebraic laws and primitive implementations). -/
  Inst : Type 1
  /-- Forgetful projection stripping primitive implementations down to the opaque context. -/
  toCtx : Inst → Ctx
  /-- Index type for typed primitive operations billed under `costModel`. -/
  OpI : Ctx → Type
  /-- Oracle signature of typed primitive operations over `ctx`. -/
  Op : (ctx : Ctx) → OracleSpec (OpI ctx)
  /-- Concrete evaluator for typed primitive operations given a full semantic instance `inst`. -/
  evalOp : (inst : Inst) → OpEval (Op (toCtx inst))
  /-- Query index type of the target security game. -/
  I_target : Ctx → Type
  /-- Oracle signature of the target security game. -/
  O_target : (ctx : Ctx) → OracleSpec (I_target ctx)
  /-- Target indistinguishability game (`left` vs `right`) at semantic instance `inst`. -/
  target : (inst : Inst) → IndGame (O_target (toCtx inst))
  /-- Query index type of the underlying hardness assumption. -/
  I_assump : Ctx → Type
  /-- Oracle signature of the underlying hardness assumption. -/
  O_assump : (ctx : Ctx) → OracleSpec (I_assump ctx)
  /-- Underlying assumption indistinguishability game (`left` vs `right`) at `inst`. -/
  assump : (inst : Inst) → IndGame (O_assump (toCtx inst))
  /-- Query bound `q` on target-game adversaries (`AdversaryQueryLe (.ofNat qBound)`). -/
  qBound : Nat
  /-- Honest Bernstein–Lange `ATCost` model billing oracle, randomness, op, and state costs. -/
  costModel : (ctx : Ctx) → CostModel (OpI ctx) (I_assump ctx) ATCost

/-- Instantiate a `ParametricIndChallenge` at a concrete semantic instance `inst : ch.Inst`. -/
abbrev ParametricIndChallenge.instantiate (ch : ParametricIndChallenge) (inst : ch.Inst) :
    SingleIndChallenge where
  title     := ch.title
  OpI       := ch.OpI (ch.toCtx inst)
  Op        := ch.Op (ch.toCtx inst)
  evalOp    := ch.evalOp inst
  I_target  := ch.I_target (ch.toCtx inst)
  O_target  := ch.O_target (ch.toCtx inst)
  target    := ch.target inst
  I_assump  := ch.I_assump (ch.toCtx inst)
  O_assump  := ch.O_assump (ch.toCtx inst)
  assump    := ch.assump inst
  qBound    := ch.qBound
  costModel := ch.costModel (ch.toCtx inst)

/-- A **cheat-proof, type-enforced parametric proof submission** to a `ParametricIndChallenge`:
its reduction `family` is polymorphic over the opaque context `ctx : ch.Ctx` (so Lean's type
system makes calling unbilled primitive implementations inside `Comp.pure` impossible!), while
`soundness` holds universally across all semantic instances `inst : ch.Inst`. -/
structure ParametricIndSubmission (ch : ParametricIndChallenge) where
  /-- Human-readable label for this proof submission. -/
  name : String
  /-- Parametric computable reduction family seeing ONLY the opaque context `ctx : ch.Ctx`. -/
  family : (ctx : ch.Ctx) → ReductionFamily (ch.Op ctx) (ch.O_assump ctx) (ch.O_target ctx)
  /-- Uniform positive weight `w` across all contexts `ctx`. -/
  weight : Nat
  /-- Proof that `weight > 0`. -/
  weightPos : 0 < weight
  /-- Proof that `(family ctx).weight = weight` for every opaque context `ctx`. -/
  weight_eq : ∀ ctx, (family ctx).weight = weight
  /-- Proven additive statistical / information-theoretic loss `δ` (may depend on `inst`, e.g. `1/|G|`). -/
  statLoss : ch.Inst → Rat
  /-- Proof that `statLoss inst ≥ 0` for every semantic instance `inst`. -/
  statLossNonneg : ∀ inst, 0 ≤ statLoss inst
  /-- Universal concrete security reduction theorem across ALL semantic instances `inst : ch.Inst`
  and ALL `qBound`-query adversaries `D`. -/
  soundness :
    ∀ (inst : ch.Inst) (D : AdversaryComp (ch.Op (ch.toCtx inst)) (ch.O_target (ch.toCtx inst)) Bool),
      AdversaryQueryLe (.ofNat ch.qBound) D →
      unsignedAdvantage (ch.evalOp inst) D (ch.target inst).left (ch.target inst).right ≤
      (weight : Rat) *
        unsignedAdvantage (ch.evalOp inst)
          (((family (ch.toCtx inst)).combine (by rw [weight_eq]; exact weightPos)).applyToAdversary D)
          (ch.assump inst).left (ch.assump inst).right + statLoss inst
  /-- Proven worst-case `ATCost` of reduction initialization across all contexts and branches. -/
  initCost : ATCost
  /-- Proven worst-case per-query `ATCost` of reduction query handling across all contexts and branches. -/
  stepCost : ATCost
  /-- Parametric initialization cost proof holding for every opaque context `ctx` and branch `idx`. -/
  initCost_sound :
    ∀ (ctx : ch.Ctx) (idx : Fin (family ctx).weight),
      AdversaryCostLe (ch.costModel ctx) initCost ((family ctx).select idx).red.initialState
  /-- Parametric per-query cost proof holding for every opaque context `ctx`, branch `idx`, and query `q₂`. -/
  stepCost_sound :
    ∀ (ctx : ch.Ctx) (idx : Fin (family ctx).weight) q₂,
      ReductionCostLe (ch.costModel ctx) stepCost (((family ctx).select idx).red.queries q₂)

/-- Instantiate a `ParametricIndSubmission` at a concrete semantic instance `inst : ch.Inst`,
producing a kernel-verified `SingleIndSubmission (ch.instantiate inst)`. -/
def ParametricIndSubmission.instantiate {ch : ParametricIndChallenge}
    (sub : ParametricIndSubmission ch) (inst : ch.Inst) :
    SingleIndSubmission (ch.instantiate inst) where
  name           := sub.name
  family         := sub.family (ch.toCtx inst)
  weightPos      := by rw [sub.weight_eq]; exact sub.weightPos
  statLoss       := sub.statLoss inst
  statLossNonneg := sub.statLossNonneg inst
  soundness      := fun D hD => by
    have h := sub.soundness inst D hD
    have hw : ((sub.family (ch.toCtx inst)).weight : Rat) = (sub.weight : Rat) := by
      rw [sub.weight_eq]
    simpa only [ParametricIndChallenge.instantiate, hw] using h
  initCost       := sub.initCost
  stepCost       := sub.stepCost
  initCost_sound := sub.initCost_sound (ch.toCtx inst)
  stepCost_sound := sub.stepCost_sound (ch.toCtx inst)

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

/-- Extract `SubmissionMetrics` directly from a `ParametricIndSubmission` at instance `inst`. -/
def ParametricIndSubmission.metrics {ch : ParametricIndChallenge}
    (sub : ParametricIndSubmission ch) (inst : ch.Inst) : SubmissionMetrics :=
  (sub.instantiate inst).metrics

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

/-! ### Reusable `AdversaryCostLe` / `ReductionCostLe` & `ObsEq` Helpers -/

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

private theorem reductionCostLe_sampleFin {OpI O_I S R : Type} [ra : ResourceAlgebra R]
    {M : CostModel OpI O_I R} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (n : Nat) (hn : 0 < n) :
    ReductionCostLe M (M.randCost (.uniformFin n hn))
      (ReductionComp.sampleFin (Op := Op) (O := O) (S := S) n hn) := by
  have h := ReductionCostLe.call (M := M) (Op := Op) (O := O) (S := S)
    (.rand (.uniformFin n hn)) Comp.pure (fun i => ReductionCostLe.pure i)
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

/-! ## 2. Live Parametric Leaderboard 1: 3-Round Luby–Rackoff Feistel (`PRF → PRP`) -/

/-- Opaque PRF handle visible to Feistel reduction programs: exposes ONLY the key type and its
uniform sampler — **NO** `F.eval` function is in scope, forcing every local PRF evaluation
to go through `.call (.op (.eval k x))`! -/
structure PRFHandle (n : Nat) : Type 1 where
  /-- Abstract key space of the underlying PRF. -/
  Key : Type
  /-- Computable uniform key sampler. -/
  sampleKey : ComputableSample Key

/-- Semantic PRF instantiation (visible ONLY to soundness proofs, never to reduction programs). -/
structure PRFInst (n : Nat) : Type 1 where
  /-- Key space of the concrete PRF. -/
  Key : Type
  /-- Computable uniform key sampler. -/
  sampleKey : ComputableSample Key
  /-- Concrete pseudorandom function `Key → BitVec n → BitVec n`. -/
  F : PRF Key (BitVec n) (BitVec n)

/-- Forgetful projection from `PRFInst n` to opaque `PRFHandle n` (erases `F`!). -/
abbrev PRFInst.toHandle {n : Nat} (inst : PRFInst n) : PRFHandle n where
  Key       := inst.Key
  sampleKey := inst.sampleKey

/-- Typed opaque PRF evaluation operation billed honestly under `feistelATCostModel`. -/
inductive PRFOpIdx (Key : Type) (n : Nat) where
  /-- Evaluate the opaque PRF `F_k(x)` on key `k` and input `x`. -/
  | eval (k : Key) (x : BitVec n)

/-- Oracle signature for opaque local PRF evaluations over `Key` and `BitVec n`. -/
def PRFOpSpec (Key : Type) (n : Nat) : OracleSpec (PRFOpIdx Key n) := fun _ => BitVec n

/-- Concrete evaluator for `PRFOpSpec Key n` given a semantic `PRF` instance `F`. -/
def evalPRFOp {Key : Type} {n : Nat} (F : PRF Key (BitVec n) (BitVec n)) :
    OpEval (PRFOpSpec Key n)
  | .eval k x => F.eval k x

/-- Opaque local PRF evaluation call inside `ReductionComp (PRFOpSpec Key n)`. -/
def ReductionComp.prfEval {O_I S Key : Type} {n : Nat} {O : OracleSpec O_I}
    (k : Key) (x : BitVec n) : ReductionComp (PRFOpSpec Key n) O S (BitVec n) :=
  ReductionComp.op (PRFOpIdx.eval k x)

/-- Honest `ATCost` model for the parametric Feistel `PRF → PRP` challenge:
both inner oracle calls and local opaque `PRFOpIdx.eval` calls cost `⟨4, 4⟩`, randomness draws
cost `⟨2, 2⟩`, and state reads/writes cost `⟨1, 1⟩`. -/
def feistelATCostModel (Key : Type) (n : Nat) : CostModel (PRFOpIdx Key n) (BitVec n) ATCost where
  oracleCost _ := ⟨4, 4⟩
  randCost _   := ⟨2, 2⟩
  opCost _     := ⟨4, 4⟩
  readCost     := ⟨1, 1⟩
  writeCost    := ⟨1, 1⟩

/-- Parametric round-1 Feistel reduction (receives ONLY opaque `ctx : PRFHandle n` — NO `F` in scope!):
delegates round 1 to the inner PRF oracle and bills both local round-2 and round-3 evaluations
honestly via `ReductionComp.prfEval` (`stepCost = ⟨13, 13⟩`). -/
def feistel3OpRed1 {n : Nat} (ctx : PRFHandle n) :
    OracleReduction (PRFOpSpec ctx.Key n) (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := ctx.Key × ctx.Key
  initialState :=
    letI := ctx.sampleKey
    (AdversaryComp.sample ctx.Key).bind fun k₂ =>
    (AdversaryComp.sample ctx.Key).map fun k₃ => (k₂, k₃)
  queries p :=
    ReductionComp.get.bind fun ks =>
    (ReductionComp.query p.2).bind fun y₁ =>
      let s₁ := p.1 ^^^ y₁
      (ReductionComp.prfEval ks.1 s₁).bind fun y₂ =>
        let s₂ := p.2 ^^^ y₂
        (ReductionComp.prfEval ks.2 s₂).bind fun y₃ =>
          Comp.pure (s₂, s₁ ^^^ y₃)

/-- Parametric round-2 Feistel reduction (receives ONLY opaque `ctx : PRFHandle n` — NO `F` in scope!):
simulates round 1 via lazy `RF₁`, delegates round 2 to the inner PRF oracle, and bills the local
round-3 evaluation honestly via `ReductionComp.prfEval` (`stepCost = ⟨12, 12⟩`). -/
def feistel3OpRed2 {n : Nat} (ctx : PRFHandle n) :
    OracleReduction (PRFOpSpec ctx.Key n) (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n) × ctx.Key
  initialState :=
    letI := ctx.sampleKey
    (AdversaryComp.sample ctx.Key).map (fun k₃ => ([], k₃))
  queries p :=
    ReductionComp.get.bind fun st =>
    (match RFTable.lookup st.1 p.2 with
      | some y₁ => Comp.pure y₁
      | none =>
        (ReductionComp.sample (BitVec n)).bind fun y₁ =>
        (ReductionComp.set ((p.2, y₁) :: st.1, st.2)).bind fun _ =>
        Comp.pure y₁).bind fun y₁ =>
      let s₁ := p.1 ^^^ y₁
      (ReductionComp.query s₁).bind fun y₂ =>
        let s₂ := p.2 ^^^ y₂
        (ReductionComp.prfEval st.2 s₂).bind fun y₃ =>
          Comp.pure (s₂, s₁ ^^^ y₃)

/-- Parametric round-3 Feistel reduction (receives ONLY opaque `ctx : PRFHandle n`):
simulates rounds 1 & 2 via lazy `RF₁, RF₂` and delegates round 3 to the inner PRF oracle
(`stepCost = ⟨10, 10⟩`). -/
def feistel3OpRed3 {n : Nat} (ctx : PRFHandle n) :
    OracleReduction (PRFOpSpec ctx.Key n) (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) :=
  feistel3_red3 (Op := PRFOpSpec ctx.Key n) n

/-- Parametric weight-3 `ReductionFamily` for 3-round Luby–Rackoff Feistel seeing ONLY `PRFHandle n`. -/
def feistel3OpFamily {n : Nat} (ctx : PRFHandle n) :
    ReductionFamily (PRFOpSpec ctx.Key n) (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) :=
  ReductionFamily.append
    (ReductionFamily.single { red := feistel3OpRed1 ctx, flip := false })
    (ReductionFamily.append
      (ReductionFamily.single { red := feistel3OpRed2 ctx, flip := false })
      (ReductionFamily.single { red := feistel3OpRed3 ctx, flip := false }))

/-- Standalone **zero-`Classical.choice`** parametric weight-3 Feistel PRF distinguisher. -/
def feistel3OpCombined {n : Nat} (ctx : PRFHandle n) :
    WinReduction (PRFOpSpec ctx.Key n) (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool Bool :=
  (feistel3OpFamily ctx).combine (Nat.zero_lt_succ 2)

#audit_constructive feistel3OpCombined

private theorem feistel3OpRed1_obsEq {n : Nat} (inst : PRFInst n)
    (o : OracleImpl (PRFSpec (BitVec n) (BitVec n))) :
    ObsEq
      ((feistel3OpRed1 inst.toHandle).apply (evalPRFOp inst.F) o)
      ((@feistel3_red1 _ (PRFOpSpec inst.Key n) inst.Key n inst.sampleKey inst.F).apply
        (evalPRFOp inst.F) o) := by
  letI := inst.sampleKey
  intro OpI Op evalOp D hD
  exact obsEq_of_correctAbstraction
    ((feistel3OpRed1 inst.toHandle).apply (evalPRFOp inst.F) o)
    ((@feistel3_red1 _ (PRFOpSpec inst.Key n) inst.Key n inst.sampleKey inst.F).apply (evalPRFOp inst.F) o)
    id (by
      refine ⟨Dist.map_id _, ?_⟩
      intro p ⟨ks, so⟩
      have hmid : ∀ d : Dist ((BitVec n × BitVec n) × ((inst.Key × inst.Key) × o.stateType)),
          d.map (mapSecond id) = d := fun d => by
        have hf : mapSecond (α := BitVec n × BitVec n)
            (id : (inst.Key × inst.Key) × o.stateType → _) = id := by
          funext x; cases x; rfl
        rw [hf, Dist.map_id]
      exact hmid _) evalOp D hD

private theorem feistel3OpRed2_obsEq {n : Nat} (inst : PRFInst n)
    (o : OracleImpl (PRFSpec (BitVec n) (BitVec n))) :
    ObsEq
      ((feistel3OpRed2 inst.toHandle).apply (evalPRFOp inst.F) o)
      ((@feistel3_red2 _ (PRFOpSpec inst.Key n) inst.Key n inst.sampleKey inst.F).apply
        (evalPRFOp inst.F) o) := by
  letI := inst.sampleKey
  intro OpI Op evalOp D hD
  exact obsEq_of_correctAbstraction
    ((feistel3OpRed2 inst.toHandle).apply (evalPRFOp inst.F) o)
    ((@feistel3_red2 _ (PRFOpSpec inst.Key n) inst.Key n inst.sampleKey inst.F).apply (evalPRFOp inst.F) o)
    id (by
      refine ⟨Dist.map_id _, ?_⟩
      intro p ⟨st, so⟩
      have hmid : ∀ d : Dist ((BitVec n × BitVec n) × ((RFTable (BitVec n) (BitVec n) × inst.Key) × o.stateType)),
          d.map (mapSecond id) = d := fun d => by
        have hf : mapSecond (α := BitVec n × BitVec n)
            (id : (RFTable (BitVec n) (BitVec n) × inst.Key) × o.stateType → _) = id := by
          funext x; cases x; rfl
        rw [hf, Dist.map_id]
      refine Eq.trans (hmid _) ?_
      dsimp only [OracleReduction.apply, feistel3OpRed2, feistel3_red2, ReductionComp.get,
        ReductionComp.set, ReductionComp.query, ReductionComp.sample, ReductionComp.prfEval,
        ReductionComp.op, Comp.query, Comp.bind, OracleReduction.evalReduction, evalPRFOp, id]
      cases RFTable.lookup st.1 p.2 <;> rfl) evalOp D hD

private theorem feistel3Op_unsignedAdvantage_eq {n : Nat} (inst : PRFInst n)
    (D : AdversaryComp (PRFOpSpec inst.Key n) (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool) :
    letI := inst.sampleKey
    unsignedAdvantage (evalPRFOp inst.F) ((feistel3OpCombined inst.toHandle).applyToAdversary D)
      inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) =
    unsignedAdvantage (evalPRFOp inst.F)
      ((feistel3_prf_red (Op := PRFOpSpec inst.Key n) inst.F).applyToAdversary D)
      inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
  dsimp only
  letI := inst.sampleKey
  have h1 : signedAdvantage (evalPRFOp inst.F) ((feistel3OpRed1 inst.toHandle).applyToAdversary D)
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) =
      signedAdvantage (evalPRFOp inst.F)
        ((feistel3_red1 (Op := PRFOpSpec inst.Key n) inst.F).applyToAdversary D)
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction]
    unfold signedAdvantage
    rw [obsEq_probBool_eq (feistel3OpRed1_obsEq inst inst.F.realOracle) (evalPRFOp inst.F) D,
      obsEq_probBool_eq (feistel3OpRed1_obsEq inst (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
        (evalPRFOp inst.F) D]
  have h2 : signedAdvantage (evalPRFOp inst.F) ((feistel3OpRed2 inst.toHandle).applyToAdversary D)
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) =
      signedAdvantage (evalPRFOp inst.F)
        ((feistel3_red2 (Op := PRFOpSpec inst.Key n) inst.F).applyToAdversary D)
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction]
    unfold signedAdvantage
    rw [obsEq_probBool_eq (feistel3OpRed2_obsEq inst inst.F.realOracle) (evalPRFOp inst.F) D,
      obsEq_probBool_eq (feistel3OpRed2_obsEq inst (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
        (evalPRFOp inst.F) D]
  let rfOrig := ReductionFamily.append
    (ReductionFamily.single (Op := PRFOpSpec inst.Key n) { red := feistel3_red1 inst.F, flip := false })
    (ReductionFamily.append
      (ReductionFamily.single (Op := PRFOpSpec inst.Key n) { red := feistel3_red2 inst.F, flip := false })
      (ReductionFamily.single (Op := PRFOpSpec inst.Key n) { red := feistel3_red3 n, flip := false }))
  have hWA : reductionFamilyWeightedAdvantage (evalPRFOp inst.F) (feistel3OpFamily inst.toHandle) D
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) =
      reductionFamilyWeightedAdvantage (evalPRFOp inst.F) rfOrig D
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    simp only [feistel3OpFamily, rfOrig, feistel3OpRed3,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_single,
      signedAdvantage_oriented_false]
    rw [h1, h2]
  have hL := reductionFamilyWeightedAdvantage_abs_combine (evalPRFOp inst.F)
    (feistel3OpFamily inst.toHandle) (Nat.zero_lt_succ 2) D
    inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))
  have hR := reductionFamilyWeightedAdvantage_abs_combine (evalPRFOp inst.F)
    rfOrig (Nat.zero_lt_succ 2) D
    inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))
  have hW : (3 : Rat) * unsignedAdvantage (evalPRFOp inst.F) ((feistel3OpCombined inst.toHandle).applyToAdversary D)
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) =
      (3 : Rat) * unsignedAdvantage (evalPRFOp inst.F)
        ((feistel3_prf_red (Op := PRFOpSpec inst.Key n) inst.F).applyToAdversary D)
        inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    calc
      (3 : Rat) * unsignedAdvantage (evalPRFOp inst.F) ((feistel3OpCombined inst.toHandle).applyToAdversary D)
            inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))
        = ((feistel3OpFamily inst.toHandle).weight : Rat) *
          unsignedAdvantage (evalPRFOp inst.F)
            (((feistel3OpFamily inst.toHandle).combine (Nat.zero_lt_succ 2)).applyToAdversary D)
            inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := rfl
      _ = (reductionFamilyWeightedAdvantage (evalPRFOp inst.F) (feistel3OpFamily inst.toHandle) D
            inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))).abs := hL.symm
      _ = (reductionFamilyWeightedAdvantage (evalPRFOp inst.F) rfOrig D
            inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))).abs := by rw [hWA]
      _ = (rfOrig.weight : Rat) *
          unsignedAdvantage (evalPRFOp inst.F) ((rfOrig.combine (Nat.zero_lt_succ 2)).applyToAdversary D)
            inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := hR
      _ = (3 : Rat) * unsignedAdvantage (evalPRFOp inst.F)
            ((feistel3_prf_red (Op := PRFOpSpec inst.Key n) inst.F).applyToAdversary D)
            inst.F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := rfl
  have hcancel : ∀ a b : Rat, (3 : Rat) * a = (3 : Rat) * b → a = b := fun a b hab => by grind
  exact hcancel _ _ hW

private theorem feistel3Op_initCost_sound {n : Nat} (ctx : PRFHandle n) :
    ∀ idx : Fin (feistel3OpFamily ctx).weight,
      AdversaryCostLe (feistelATCostModel ctx.Key n) ⟨4, 4⟩
        ((feistel3OpFamily ctx).select idx).red.initialState := by
  letI := ctx.sampleKey
  refine reductionFamily_append_initCost ?_ (reductionFamily_append_initCost ?_ ?_)
  · refine reductionFamily_single_initCost ?_
    dsimp only [feistel3OpRed1]
    refine AdversaryCostLe.mono
      (AdversaryCostLe.bind (adversaryCostLe_sample ctx.Key)
        (fun _ => AdversaryCostLe.map _ (adversaryCostLe_sample ctx.Key))) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_initCost ?_
    dsimp only [feistel3OpRed2]
    refine AdversaryCostLe.mono
      (AdversaryCostLe.map _ (adversaryCostLe_sample ctx.Key)) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_initCost ?_
    dsimp only [feistel3OpRed3, feistel3_red3]
    refine AdversaryCostLe.mono (AdversaryCostLe.pure _) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.zero]
    exact ⟨by omega, by omega⟩

private theorem feistel3Op_stepCost_sound {n : Nat} (ctx : PRFHandle n) :
    ∀ (idx : Fin (feistel3OpFamily ctx).weight) p,
      ReductionCostLe (feistelATCostModel ctx.Key n) ⟨13, 13⟩
        (((feistel3OpFamily ctx).select idx).red.queries p) := by
  refine reductionFamily_append_stepCost ?_ (reductionFamily_append_stepCost ?_ ?_)
  · refine reductionFamily_single_stepCost (fun p => ?_)
    dsimp only [feistel3OpRed1, ReductionComp.prfEval]
    refine ReductionCostLe.mono
      (ReductionCostLe.bind reductionCostLe_get fun ks =>
       ReductionCostLe.bind (reductionCostLe_query p.2) fun y₁ =>
       ReductionCostLe.bind (reductionCostLe_op (PRFOpIdx.eval ks.1 (p.1 ^^^ y₁))) fun y₂ =>
       ReductionCostLe.bind (reductionCostLe_op (PRFOpIdx.eval ks.2 (p.2 ^^^ y₂))) fun _ =>
       ReductionCostLe.pure _) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_stepCost (fun p => ?_)
    dsimp only [feistel3OpRed2, ReductionComp.prfEval]
    refine ReductionCostLe.mono
      (ReductionCostLe.bind reductionCostLe_get fun st =>
       ReductionCostLe.bind (c₁ := (⟨3, 3⟩ : ATCost)) (c₂ := (⟨8, 8⟩ : ATCost))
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
           (ReductionCostLe.bind (reductionCostLe_query (p.1 ^^^ y₁)) fun y₂ =>
            ReductionCostLe.bind (reductionCostLe_op (PRFOpIdx.eval st.2 (p.2 ^^^ y₂))) fun _ =>
            ReductionCostLe.pure _)
           (by dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]; exact ⟨by omega, by omega⟩))) ?_
    dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, feistelATCostModel]
    exact ⟨by omega, by omega⟩
  · refine reductionFamily_single_stepCost (fun p => ?_)
    dsimp only [feistel3OpRed3, feistel3_red3]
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

/-- **Parametric Challenge 1**: 3-Round Luby–Rackoff Feistel `PRF → PRP` against `q`-query
adversaries. Reduction submissions see ONLY `PRFHandle n` (never `F.eval`), so every local
PRF call is enforced by Lean's type system to go through `PRFOpSpec`. -/
def feistelParamChallenge (n q : Nat) : ParametricIndChallenge where
  title     := s!"3-Round Luby-Rackoff Feistel (n={n}, q={q})"
  Ctx       := PRFHandle n
  Inst      := PRFInst n
  toCtx     := PRFInst.toHandle
  OpI ctx   := PRFOpIdx ctx.Key n
  Op ctx    := PRFOpSpec ctx.Key n
  evalOp i  := evalPRFOp i.F
  I_target _ := BitVec n × BitVec n
  O_target _ := PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)
  target i  := letI := i.sampleKey; SecurePRP (feistel3 i.F)
  I_assump _ := BitVec n
  O_assump _ := PRFSpec (BitVec n) (BitVec n)
  assump i  := letI := i.sampleKey; SecurePRF i.F
  qBound    := q
  costModel ctx := feistelATCostModel ctx.Key n

/-- **Verified Parametric Submission 1A (Tight)**: Bellare–Rogaway deferred-`RF₁` tight 3-round
Feistel proof with weight `3`, `initCost = ⟨4, 4⟩`, `stepCost = ⟨13, 13⟩` (honestly billing
round-2/3 local PRF calls!), and statistical loss `q(q-1)/2^n + (q(q-1)/2)/2^(2n)`. -/
def feistelTightParamSubmission (n q : Nat) :
    ParametricIndSubmission (feistelParamChallenge n q) where
  name           := "Feistel-3R Tight (BR)"
  family ctx     := feistel3OpFamily ctx
  weight         := 3
  weightPos      := Nat.zero_lt_succ 2
  weight_eq _    := rfl
  statLoss _     :=
    ((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat)
  statLossNonneg _ := by
    have h1 := rat_div_nonneg (rat_natCast_nonneg (q * (q - 1))) (rat_natCast_nonneg (2 ^ n))
    have h2 := rat_div_nonneg (rat_natCast_nonneg (q * (q - 1) / 2)) (rat_natCast_nonneg (2 ^ n * 2 ^ n))
    grind
  soundness inst D hD := by
    letI := inst.sampleKey
    have h := feistel3_prp_tight_security (evalOp := evalPRFOp inst.F) inst.F q D hD
    have heq := feistel3Op_unsignedAdvantage_eq inst D
    dsimp only [feistelParamChallenge, SecurePRF]
    change unsignedAdvantage (evalPRFOp inst.F) D _ _ ≤
      (3 : Rat) * unsignedAdvantage (evalPRFOp inst.F)
        ((feistel3OpCombined inst.toHandle).applyToAdversary D) _ _ +
      (((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
       ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat))
    rw [heq, ← Rat.add_assoc]
    exact h
  initCost       := ⟨4, 4⟩
  stepCost       := ⟨13, 13⟩
  initCost_sound := feistel3Op_initCost_sound
  stepCost_sound := feistel3Op_stepCost_sound

/-- **Verified Parametric Submission 1B (Coarse)**: Coarse 3-round Feistel proof with the same
parametric weight-3 reduction (`stepCost = ⟨13, 13⟩`) and looser statistical loss
`2q²/2^n + q²/2^(2n)`. -/
def feistelCoarseParamSubmission (n q : Nat) :
    ParametricIndSubmission (feistelParamChallenge n q) where
  name           := "Feistel-3R Coarse"
  family ctx     := feistel3OpFamily ctx
  weight         := 3
  weightPos      := Nat.zero_lt_succ 2
  weight_eq _    := rfl
  statLoss _     :=
    ((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    ((q * q : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat)
  statLossNonneg _ := by
    have h1 := rat_div_nonneg (rat_natCast_nonneg (2 * q * q)) (rat_natCast_nonneg (2 ^ n))
    have h2 := rat_div_nonneg (rat_natCast_nonneg (q * q)) (rat_natCast_nonneg (2 ^ n * 2 ^ n))
    grind
  soundness inst D hD := by
    letI := inst.sampleKey
    have h := feistel3_prp_coarse_security (evalOp := evalPRFOp inst.F) inst.F q D hD
    have heq := feistel3Op_unsignedAdvantage_eq inst D
    dsimp only [feistelParamChallenge, SecurePRF]
    change unsignedAdvantage (evalPRFOp inst.F) D _ _ ≤
      (3 : Rat) * unsignedAdvantage (evalPRFOp inst.F)
        ((feistel3OpCombined inst.toHandle).applyToAdversary D) _ _ +
      (((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
       ((q * q : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat))
    rw [heq, ← Rat.add_assoc]
    exact h
  initCost       := ⟨4, 4⟩
  stepCost       := ⟨13, 13⟩
  initCost_sound := feistel3Op_initCost_sound
  stepCost_sound := feistel3Op_stepCost_sound

/-- **Leaderboard Theorem 1 (Strict Dominance)**: for every semantic PRF instance `inst : PRFInst n`
and every `q ≥ 1`, the tight Bellare–Rogaway Luby–Rackoff submission **strictly Pareto-dominates**
the coarse submission! -/
theorem feistelLeaderboard_tight_dominates_coarse {n : Nat} (inst : PRFInst n)
    (q : Nat) (hq : 1 ≤ q) :
    ((feistelTightParamSubmission n q).metrics inst).dominates
      ((feistelCoarseParamSubmission n q).metrics inst) = true := by
  letI := inst.sampleKey
  have hlt : ((feistelTightParamSubmission n q).metrics inst).statLoss <
      ((feistelCoarseParamSubmission n q).metrics inst).statLoss := by
    have hdom := feistel3_tight_strictly_dominates_coarse (evalOp := evalPRFOp inst.F) inst.F q hq
    rw [feistel3_prp_tight_statLoss, feistel3_prp_coarse_statLoss] at hdom
    exact hdom
  have hle : ((feistelTightParamSubmission n q).metrics inst).statLoss ≤
      ((feistelCoarseParamSubmission n q).metrics inst).statLoss := Rat.le_of_lt hlt
  have hW : ((feistelTightParamSubmission n q).metrics inst).weight =
      ((feistelCoarseParamSubmission n q).metrics inst).weight := rfl
  have hAT : ((feistelTightParamSubmission n q).metrics inst).totalOverheadAT =
      ((feistelCoarseParamSubmission n q).metrics inst).totalOverheadAT := rfl
  unfold SubmissionMetrics.dominates
  rw [hW, hAT]
  simp [hle, hlt]

/-! ## 3. Live Parametric Leaderboard 2: ElGamal `IND-CPA-Pub` over Opaque `GroupHandle` -/

/-- Opaque cyclic-group handle visible to ElGamal reduction programs:
exposes **ONLY** the abstract carrier type `G`, its order `order` (`0 < order`), and generator `gen`.
Contains **NO** `mul`, **NO** `pow`, **NO** `inv`, and **NO** `log`, so Lean's type system makes
unbilled group arithmetic inside `Comp.pure` un-typecheckable! -/
structure GroupHandle : Type 1 where
  /-- Abstract group element carrier type (opaque to reductions). -/
  G : Type
  /-- Group order `|G|`. -/
  order : Nat
  /-- Positivity of `order` (for uniform scalar sampling `Fin order`). -/
  orderPos : 0 < order
  /-- Distinguished generator `g : G`. -/
  gen : G

/-- Semantic prime-order cyclic group instance (visible ONLY to soundness proofs). -/
structure PrimeGroupInst : Type 1 where
  /-- Concrete carrier type. -/
  G : Type
  /-- Prime-order cyclic group operations and laws. -/
  grp : PrimeOrderCyclicGroup G

/-- Forgetful projection from `PrimeGroupInst` to opaque `GroupHandle` (erases `mul`, `pow`, `inv`, `log`!). -/
abbrev PrimeGroupInst.toHandle (inst : PrimeGroupInst) : GroupHandle where
  G        := inst.G
  order    := inst.grp.order
  orderPos := inst.grp.order_pos
  gen      := inst.grp.gen

/-- Typed primitive group operations billed honestly under the ElGamal leaderboard `CostModel`.
Because reductions receive only `GroupHandle` (no `mul`/`pow` in scope), every group operation
**must** go through `.call (.op ...)`. -/
inductive GroupOpIdx (G : Type) where
  /-- Group multiplication `a * b`. -/
  | mul (a b : G)
  /-- Group exponentiation `base ^ exp`. -/
  | pow (base : G) (exp : Nat)
  /-- Group inversion `a⁻¹`. -/
  | inv (a : G)

/-- Oracle signature for opaque group operations over `G`. -/
def GroupOpSpec (G : Type) : OracleSpec (GroupOpIdx G) := fun _ => G

/-- Concrete semantics for `GroupOpSpec G` given a `FiniteCyclicGroup G` instance. -/
def evalGroupOp (G : Type) [grp : FiniteCyclicGroup G] : OpEval (GroupOpSpec G)
  | .mul a b      => grp.mul a b
  | .pow base exp => grp.pow base exp
  | .inv a        => grp.inv a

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
    | .inv _   => ⟨4, 2⟩
  readCost     := ⟨1, 1⟩
  writeCost    := ⟨1, 1⟩

/-- **Parametric Challenge 2**: Multi-message ElGamal `IND-CPA-Pub` from `DecisionalDH` against
`q`-query adversaries. Reduction submissions see ONLY `GroupHandle` (NO `FiniteCyclicGroup`
in scope!), making unbilled group operations inside `Comp.pure` impossible by typing! -/
def elGamalParamChallenge (q : Nat) : ParametricIndChallenge where
  title     := s!"ElGamal Multi-Message IND-CPA-Pub (q={q})"
  Ctx       := GroupHandle
  Inst      := PrimeGroupInst
  toCtx     := PrimeGroupInst.toHandle
  OpI ctx   := GroupOpIdx ctx.G
  Op ctx    := GroupOpSpec ctx.G
  evalOp i  := letI := i.grp.toFiniteCyclicGroup; evalGroupOp i.G
  I_target ctx := Unit ⊕ (ctx.G × ctx.G)
  O_target ctx := PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)
  target i  := letI := i.grp.toFiniteCyclicGroup; IndCpaPub (elGamal i.G)
  I_assump _ := Unit
  O_assump ctx := DDHSpec ctx.G
  assump i  := letI := i.grp.toFiniteCyclicGroup; DecisionalDH i.G
  qBound    := q
  costModel ctx := groupATCostModel ctx.G

/-! ### 3A. Strictly Parametric Tight Weight-2 Random-Self-Reducibility Reduction -/

/-- Strictly parametric opaque-`GroupOp` random-self-reducibility reduction:
receives **ONLY** `ctx : GroupHandle` (no `FiniteCyclicGroup` in scope!). Every one of its
`4 pow + 3 mul + 2 rand + 1 read` operations per query goes through `.call (.op ...)` / `.rand`. -/
def ddhTightParamRed (ctx : GroupHandle) (b : Bool) :
    OracleReduction (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) where
  stateType := ctx.G × ctx.G × ctx.G
  initialState := AdversaryComp.query ()
  queries q :=
    match q with
    | .inl () =>
      ReductionComp.get.bind fun st =>
      Comp.pure st.1
    | .inr p =>
      ReductionComp.get.bind fun st =>
      (ReductionComp.sampleFin ctx.order ctx.orderPos).bind fun u =>
      (ReductionComp.sampleFin ctx.order ctx.orderPos).bind fun v =>
      (ReductionComp.groupPow st.2.1 u.val).bind fun p₁ =>
      (ReductionComp.groupPow ctx.gen v.val).bind fun p₂ =>
      (ReductionComp.groupMul p₁ p₂).bind fun c₁ =>
      (ReductionComp.groupPow st.2.2 u.val).bind fun p₃ =>
      (ReductionComp.groupPow st.1 v.val).bind fun p₄ =>
      (ReductionComp.groupMul p₃ p₄).bind fun prod =>
      let m := if b then p.2 else p.1
      (ReductionComp.groupMul m prod).bind fun c₂ =>
      Comp.pure (c₁, c₂)

/-- Strictly parametric weight-2 reduction family for Tight Random-Self-Reducibility ElGamal. -/
def ddhTightParamFamily (ctx : GroupHandle) :
    ReductionFamily (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) :=
  ReductionFamily.append
    (ReductionFamily.single { red := ddhTightParamRed ctx false, flip := false })
    (ReductionFamily.single { red := ddhTightParamRed ctx true,  flip := true  })

/-- Standalone **zero-`Classical.choice`** strictly parametric tight weight-2 DDH distinguisher. -/
def ddhTightParamCombined (ctx : GroupHandle) :
    WinReduction (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) Bool Bool :=
  (ddhTightParamFamily ctx).combine (Nat.zero_lt_succ 1)

#audit_constructive ddhTightParamCombined

private theorem ddhTightParamRed_obsEq (inst : PrimeGroupInst) (b : Bool)
    (o : OracleImpl (DDHSpec inst.G)) :
    letI := inst.grp.toFiniteCyclicGroup
    ObsEq
      ((ddhTightParamRed inst.toHandle b).apply (evalGroupOp inst.G) o)
      ((ddhTightRerandRed (Op := GroupOpSpec inst.G) inst.G b).apply (evalGroupOp inst.G) o) := by
  letI := inst.grp.toFiniteCyclicGroup
  intro OpI Op evalOp D hD
  exact obsEq_of_correctAbstraction
    ((ddhTightParamRed inst.toHandle b).apply (evalGroupOp inst.G) o)
    ((ddhTightRerandRed (Op := GroupOpSpec inst.G) inst.G b).apply (evalGroupOp inst.G) o)
    id (by
      refine ⟨Dist.map_id _, ?_⟩
      intro query ⟨st, so⟩
      cases query with
      | inl u => cases u; rfl
      | inr p =>
        have hmid : ∀ d : Dist ((inst.G × inst.G) × ((inst.G × inst.G × inst.G) × o.stateType)),
            d.map (mapSecond id) = d := fun d => by
          have hf : mapSecond (α := inst.G × inst.G)
              (id : (inst.G × inst.G × inst.G) × o.stateType → _) = id := by
            funext x; cases x; rfl
          rw [hf, Dist.map_id]
        exact hmid _) evalOp D hD

private theorem ddhTightParam_unsignedAdvantage_eq (inst : PrimeGroupInst)
    (D : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (inst.G × inst.G)) Bool) :
    letI := inst.grp.toFiniteCyclicGroup
    unsignedAdvantage (evalGroupOp inst.G) ((ddhTightParamCombined inst.toHandle).applyToAdversary D)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
    unsignedAdvantage (evalGroupOp inst.G)
      ((ddh_elGamal_tight_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G).applyToAdversary D)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
  letI := inst.grp.toFiniteCyclicGroup
  have hbranch : ∀ b : Bool,
      signedAdvantage (evalGroupOp inst.G) ((ddhTightParamRed inst.toHandle b).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      signedAdvantage (evalGroupOp inst.G)
        ((ddhTightRerandRed (Op := GroupOpSpec inst.G) inst.G b).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    intro b
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction]
    unfold signedAdvantage
    rw [obsEq_probBool_eq (ddhTightParamRed_obsEq inst b (ddhRealOracle inst.G)) (evalGroupOp inst.G) D,
      obsEq_probBool_eq (ddhTightParamRed_obsEq inst b (ddhIdealOracle inst.G)) (evalGroupOp inst.G) D]
  have hL := signedAdvantage_reductionFamily_combine (evalGroupOp inst.G)
    (ddhTightParamFamily inst.toHandle) (Nat.zero_lt_succ 1) D
    (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
  have hR := signedAdvantage_reductionFamily_combine (evalGroupOp inst.G)
    (ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G) (Nat.zero_lt_succ 1) D
    (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
  have hSum :
      sumRat ((List.finRange (ddhTightParamFamily inst.toHandle).weight).map fun idx =>
        signedAdvantage (evalGroupOp inst.G) (((ddhTightParamFamily inst.toHandle).select idx).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G)) =
      sumRat ((List.finRange (ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G).weight).map fun idx =>
        signedAdvantage (evalGroupOp inst.G)
          (((ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G).select idx).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G)) := by
    dsimp only [ddhTightParamFamily, ddh_elGamal_tight_indCpaPub_family, ReductionFamily.weight,
      ReductionFamily.select]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      sumRat_cons, sumRat_nil, Fin.val_zero, Fin.val_succ, Nat.zero_lt_one,
      ↓reduceDIte, Nat.lt_irrefl, signedAdvantage_oriented_false, signedAdvantage_oriented_true]
    rw [hbranch false, hbranch true]
  have hW : (2 : Rat) * signedAdvantage (evalGroupOp inst.G) ((ddhTightParamCombined inst.toHandle).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      (2 : Rat) * signedAdvantage (evalGroupOp inst.G)
        ((ddh_elGamal_tight_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    change ((ddhTightParamFamily inst.toHandle).weight : Rat) *
        signedAdvantage (evalGroupOp inst.G)
          (((ddhTightParamFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      ((ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G).weight : Rat) *
        signedAdvantage (evalGroupOp inst.G)
          (((ddh_elGamal_tight_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G).combine (Nat.zero_lt_succ 1)).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    rw [hL, hR, hSum]
  unfold unsignedAdvantage
  have hs : signedAdvantage (evalGroupOp inst.G) ((ddhTightParamCombined inst.toHandle).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      signedAdvantage (evalGroupOp inst.G)
        ((ddh_elGamal_tight_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by grind
  rw [hs]

private theorem ddhTightParam_initCost_sound (ctx : GroupHandle) :
    ∀ idx : Fin (ddhTightParamFamily ctx).weight,
      AdversaryCostLe (groupATCostModel ctx.G) ⟨1, 1⟩
        ((ddhTightParamFamily ctx).select idx).red.initialState := by
  have h1 : ∀ b : Bool,
      AdversaryCostLe (groupATCostModel ctx.G) ⟨1, 1⟩ (ddhTightParamRed ctx b).initialState := fun b => by
    dsimp only [ddhTightParamRed]
    exact adversaryCostLe_query ()
  exact reductionFamily_append_initCost
    (reductionFamily_single_initCost (h1 false))
    (reductionFamily_single_initCost (h1 true))

private theorem ddhTightParam_stepCost_sound (ctx : GroupHandle) :
    ∀ (idx : Fin (ddhTightParamFamily ctx).weight) q₂,
      ReductionCostLe (groupATCostModel ctx.G) ⟨145, 267⟩
        (((ddhTightParamFamily ctx).select idx).red.queries q₂) := by
  have h1 : ∀ (b : Bool) q₂,
      ReductionCostLe (groupATCostModel ctx.G) ⟨145, 267⟩ ((ddhTightParamRed ctx b).queries q₂) := by
    intro b q₂
    cases q₂ with
    | inl u =>
      dsimp only [ddhTightParamRed]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind reductionCostLe_get fun _ => ReductionCostLe.pure _) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
    | inr p =>
      dsimp only [ddhTightParamRed, ReductionComp.groupPow, ReductionComp.groupMul]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind reductionCostLe_get fun st =>
         ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun u =>
         ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun v =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow st.2.1 u.val)) fun p₁ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow ctx.gen v.val)) fun p₂ =>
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

/-- **Verified Parametric Submission 2B (Tight)**: Weight-`2` random-self-reducibility ElGamal
`IND-CPA-Pub` submission over opaque `GroupHandle` (`statLoss = 1 / |G|`, `initCost = ⟨1, 1⟩`,
`stepCost = ⟨145, 267⟩` = `4 pow + 3 mul + 2 rand + 1 read` per query). -/
def elGamalTightParamSubmission (q : Nat) :
    ParametricIndSubmission (elGamalParamChallenge q) where
  name           := "ElGamal Tight (RSR)"
  family ctx     := ddhTightParamFamily ctx
  weight         := 2
  weightPos      := Nat.zero_lt_succ 1
  weight_eq _    := rfl
  statLoss inst  := (1 : Rat) / (inst.grp.order : Rat)
  statLossNonneg inst := rat_div_nonneg (by grind) (rat_natCast_nonneg inst.grp.order)
  soundness inst D _ := by
    letI := inst.grp
    have h := ddh_elGamal_tight_indCpaPub_security (evalOp := evalGroupOp inst.G) inst.G D
    have heq := ddhTightParam_unsignedAdvantage_eq inst D
    dsimp only [elGamalParamChallenge, IndCpaPub, DecisionalDH]
    change unsignedAdvantage (evalGroupOp inst.G) D _ _ ≤
      (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
        ((ddhTightParamCombined inst.toHandle).applyToAdversary D) _ _ +
      (1 : Rat) / (inst.grp.order : Rat)
    rw [heq]
    exact h
  initCost       := ⟨1, 1⟩
  stepCost       := ⟨145, 267⟩
  initCost_sound := ddhTightParam_initCost_sound
  stepCost_sound := ddhTightParam_stepCost_sound

/-! ### 3B. Strictly Parametric Hybrid Weight-`2q` Reduction -/

/-- Strictly parametric opaque-`GroupOp` single-stage hybrid reduction for query `i : Fin q` and
orientation `b : Bool` (receives **ONLY** `ctx : GroupHandle` — no `FiniteCyclicGroup` in scope!):
total worst-case per-query cost is `⟨73, 135⟩` (`2 pow + 1 mul + 1 rand + 1 oracle + 1 read + 1 write`). -/
def ddhHybridParamStepRed (ctx : GroupHandle) (q : Nat) (i : Fin q) (b : Bool) :
    OracleReduction (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) where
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
        (ReductionComp.sampleFin ctx.order ctx.orderPos).bind fun r =>
        (ReductionComp.groupPow ctx.gen r.val).bind fun c₁ =>
        (ReductionComp.groupPow t.1 r.val).bind fun shared =>
        (ReductionComp.groupMul p.2 shared).bind fun c₂ =>
        Comp.pure (c₁, c₂)
      else if cnt = i.val then
        let m := if b then p.2 else p.1
        (ReductionComp.groupMul m t.2.2).bind fun c₂ =>
        Comp.pure (t.2.1, c₂)
      else
        (ReductionComp.sampleFin ctx.order ctx.orderPos).bind fun r =>
        (ReductionComp.groupPow ctx.gen r.val).bind fun c₁ =>
        (ReductionComp.groupPow t.1 r.val).bind fun shared =>
        (ReductionComp.groupMul p.1 shared).bind fun c₂ =>
        Comp.pure (c₁, c₂)

/-- Strictly parametric weight-`2 * q` hybrid reduction family for ElGamal `IND-CPA-Pub`. -/
def ddhHybridParamFamily (ctx : GroupHandle) (q : Nat) :
    ReductionFamily (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) :=
  ReductionFamily.family q fun i =>
    ReductionFamily.append
      (ReductionFamily.single { red := ddhHybridParamStepRed ctx q i false, flip := false })
      (ReductionFamily.single { red := ddhHybridParamStepRed ctx q i true,  flip := true  })

/-- Weight of `ddhHybridParamFamily ctx q` is `2 * q`. -/
theorem ddhHybridParamFamily_weight (ctx : GroupHandle) (q : Nat) :
    (ddhHybridParamFamily ctx q).weight = 2 * q := by
  have hsum : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => 2) = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp only [ReductionFamily.sumFinNat, ih]; omega
  exact hsum q

/-- Choice-free proof that `0 < (ddhHybridParamFamily ctx q).weight` whenever `0 < q`. -/
private theorem ddhHybridParamFamily_weightPos (ctx : GroupHandle) (q : Nat) (hq : 0 < q) :
    0 < (ddhHybridParamFamily ctx q).weight := by
  rw [ddhHybridParamFamily_weight]
  exact Nat.mul_pos (Nat.zero_lt_succ 1) hq

/-- Standalone **zero-`Classical.choice`** strictly parametric hybrid weight-`2q` DDH distinguisher. -/
def ddhHybridParamCombined (ctx : GroupHandle) (q : Nat) (hq : 0 < q) :
    WinReduction (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) Bool Bool :=
  (ddhHybridParamFamily ctx q).combine (ddhHybridParamFamily_weightPos ctx q hq)

#audit_constructive ddhHybridParamCombined

private theorem ddhHybridParamStepRed_obsEq_nested (inst : PrimeGroupInst)
    (q : Nat) (i : Fin q) (b : Bool) (initDist : Dist (inst.G × inst.G × inst.G)) :
    letI := inst.grp.toFiniteCyclicGroup
    let o : OracleImpl (DDHSpec inst.G) :=
      { stateType := inst.G × inst.G × inst.G, initialState := initDist, queries := fun _ st => Dist.pure (st, st) }
    ObsEq
      ((ddhHybridParamStepRed inst.toHandle q i b).apply (evalGroupOp inst.G) o)
      ((otsToIndCpaPubStepRed (Op := GroupOpSpec inst.G) (elGamal inst.G) q i).apply (evalGroupOp inst.G)
        ((pubLorProjectRed (Op := GroupOpSpec inst.G) inst.G inst.G (inst.G × inst.G) b).apply (evalGroupOp inst.G)
          ((ddhToElGamalRed (Op := GroupOpSpec inst.G) inst.G).apply (evalGroupOp inst.G) o))) := by
  letI := inst.grp.toFiniteCyclicGroup
  intro o
  obs_eq_by_abstraction (fun st : Nat × (inst.G × inst.G × inst.G) => (st.1, ((), (decide (i.val < st.1), st.2))))
  refine ⟨?_, ?_⟩
  · simp only [OracleReduction.apply, ddhHybridParamStepRed, otsToIndCpaPubStepRed,
      pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed,
      OracleReduction.evalAdversaryState, Dist.map_bind, Dist.map_pure,
      Nat.not_lt_zero, decide_false, o]
    rfl
  · intro query st
    dsimp only [OracleReduction.apply, ddhHybridParamStepRed, o] at st
    rcases st with ⟨cnt, t⟩
    change ((((ddhHybridParamStepRed inst.toHandle q i b).apply (evalGroupOp inst.G) o).queries query (cnt, t)).map
        (mapSecond fun st : Nat × (inst.G × inst.G × inst.G) => (st.1, ((), (decide (i.val < st.1), st.2))))) =
      ((otsToIndCpaPubStepRed (Op := GroupOpSpec inst.G) (elGamal inst.G) q i).apply (evalGroupOp inst.G)
        ((pubLorProjectRed (Op := GroupOpSpec inst.G) inst.G inst.G (inst.G × inst.G) b).apply (evalGroupOp inst.G)
          ((ddhToElGamalRed (Op := GroupOpSpec inst.G) inst.G).apply (evalGroupOp inst.G) o))).queries query
        (cnt, ((), (decide (i.val < cnt), t)))
    cases query with
    | inl u => cases u; rfl
    | inr p =>
      by_cases hlt : cnt < i.val
      · have hdec1 : decide (i.val < cnt) = false := by simp; omega
        have hdec2 : decide (i.val < cnt + 1) = false := by simp; omega
        simp only [OracleReduction.apply, ddhHybridParamStepRed, otsToIndCpaPubStepRed,
          pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed, elGamal,
          PrimeGroupInst.toHandle, ReductionComp.get, ReductionComp.set, ReductionComp.query,
          ReductionComp.sampleFin, ReductionComp.sample, ReductionComp.groupPow,
          ReductionComp.groupMul, ReductionComp.op, Comp.query, Comp.bind,
          OracleReduction.evalReduction, evalGroupOp,
          hlt, ↓reduceIte, Dist.pure_bind, Dist.map_bind, Dist.map_pure, o]
        apply congrArg (Dist.bind (Dist.uniformFin inst.grp.order inst.grp.order_pos))
        funext r
        dsimp only [mapSecond]
        rw [hdec1, hdec2]
        rfl
      · by_cases heq : cnt = i.val
        · subst heq
          have hdec2 : decide (i.val < i.val + 1) = true := by simp
          simp only [OracleReduction.apply, ddhHybridParamStepRed, otsToIndCpaPubStepRed,
            pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed, elGamal,
            PrimeGroupInst.toHandle, ReductionComp.get, ReductionComp.set, ReductionComp.query,
            ReductionComp.sampleFin, ReductionComp.sample, ReductionComp.groupPow,
            ReductionComp.groupMul, ReductionComp.op, Comp.query, Comp.bind,
            OracleReduction.evalReduction, evalGroupOp,
            hlt, ↓reduceIte, decide_false, Bool.false_eq_true, Dist.pure_bind, Dist.map_pure, o]
          dsimp only [mapSecond]
          rw [hdec2]
        · have hdec1 : decide (i.val < cnt) = true := by simp; omega
          have hdec2 : decide (i.val < cnt + 1) = true := by simp; omega
          simp only [OracleReduction.apply, ddhHybridParamStepRed, otsToIndCpaPubStepRed,
            pubLorProjectRed, OracleReduction.stateless, ddhToElGamalRed, elGamal,
            PrimeGroupInst.toHandle, ReductionComp.get, ReductionComp.set, ReductionComp.query,
            ReductionComp.sampleFin, ReductionComp.sample, ReductionComp.groupPow,
            ReductionComp.groupMul, ReductionComp.op, Comp.query, Comp.bind,
            OracleReduction.evalReduction, evalGroupOp,
            hlt, heq, ↓reduceIte, Dist.pure_bind, Dist.map_bind, Dist.map_pure, o]
          apply congrArg (Dist.bind (Dist.uniformFin inst.grp.order inst.grp.order_pos))
          funext r
          dsimp only [mapSecond]
          rw [hdec1, hdec2]
          rfl

private theorem ddhHybridParam_unsignedAdvantage_eq (inst : PrimeGroupInst)
    (q : Nat) (hq : 0 < q)
    (D : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (inst.G × inst.G)) Bool) :
    letI := inst.grp.toFiniteCyclicGroup
    unsignedAdvantage (evalGroupOp inst.G) ((ddhHybridParamCombined inst.toHandle q hq).applyToAdversary D)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
    unsignedAdvantage (evalGroupOp inst.G)
      ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G q hq).applyToAdversary D)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
  letI := inst.grp.toFiniteCyclicGroup
  have hstep : ∀ (i : Fin q) (b : Bool),
      signedAdvantage (evalGroupOp inst.G) ((ddhHybridParamStepRed inst.toHandle q i b).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      signedAdvantage (evalGroupOp inst.G)
        ((ddhToElGamalRed (Op := GroupOpSpec inst.G) inst.G).applyToAdversary
          ((pubLorProjectRed (Op := GroupOpSpec inst.G) inst.G inst.G (inst.G × inst.G) b).applyToAdversary
            ((otsToIndCpaPubStepRed (Op := GroupOpSpec inst.G) (elGamal inst.G) q i).applyToAdversary D)))
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    intro i b
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction,
      ← signedAdvantage_reduction, ← signedAdvantage_reduction]
    have hR : Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((ddhHybridParamStepRed inst.toHandle q i b).apply (evalGroupOp inst.G) (ddhRealOracle inst.G))) =
        Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((otsToIndCpaPubStepRed (Op := GroupOpSpec inst.G) (elGamal inst.G) q i).apply (evalGroupOp inst.G)
            ((pubLorProjectRed (Op := GroupOpSpec inst.G) inst.G inst.G (inst.G × inst.G) b).apply (evalGroupOp inst.G)
              ((ddhToElGamalRed (Op := GroupOpSpec inst.G) inst.G).apply (evalGroupOp inst.G) (ddhRealOracle inst.G))))) :=
      obsEq_probBool_eq (ddhHybridParamStepRed_obsEq_nested inst q i b (ddhRealOracle inst.G).initialState)
        (evalGroupOp inst.G) D
    have hI : Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((ddhHybridParamStepRed inst.toHandle q i b).apply (evalGroupOp inst.G) (ddhIdealOracle inst.G))) =
        Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((otsToIndCpaPubStepRed (Op := GroupOpSpec inst.G) (elGamal inst.G) q i).apply (evalGroupOp inst.G)
            ((pubLorProjectRed (Op := GroupOpSpec inst.G) inst.G inst.G (inst.G × inst.G) b).apply (evalGroupOp inst.G)
              ((ddhToElGamalRed (Op := GroupOpSpec inst.G) inst.G).apply (evalGroupOp inst.G) (ddhIdealOracle inst.G))))) :=
      obsEq_probBool_eq (ddhHybridParamStepRed_obsEq_nested inst q i b (ddhIdealOracle inst.G).initialState)
        (evalGroupOp inst.G) D
    unfold signedAdvantage
    rw [hR, hI]
  have hWA : reductionFamilyWeightedAdvantage (evalGroupOp inst.G) (ddhHybridParamFamily inst.toHandle q) D
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
        (ddh_elGamal_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G q) D
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    simp only [ddhHybridParamFamily, ddh_elGamal_indCpaPub_family,
      reductionFamilyWeightedAdvantage_family]
    apply sumRat_congr
    intro i _
    simp only [reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_append,
      reductionFamilyWeightedAdvantage_flip, reductionFamilyWeightedAdvantage_single,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true]
    rw [hstep i false, hstep i true]
  have hL := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
    (ddhHybridParamFamily inst.toHandle q) (ddhHybridParamFamily_weightPos inst.toHandle q hq) D
    (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
  have hR := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
    (ddh_elGamal_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G q)
    (by rw [ddh_elGamal_indCpaPub_family_weight]; omega) D
    (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
  have hWL : ((ddhHybridParamFamily inst.toHandle q).weight : Rat) = ((2 * q : Nat) : Rat) := by
    rw [ddhHybridParamFamily_weight]
  have hWR : ((ddh_elGamal_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G q).weight : Rat) = ((2 * q : Nat) : Rat) := by
    rw [ddh_elGamal_indCpaPub_family_weight]
  have hEqAbs : ((2 * q : Nat) : Rat) *
        unsignedAdvantage (evalGroupOp inst.G) ((ddhHybridParamCombined inst.toHandle q hq).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      ((2 * q : Nat) : Rat) *
        unsignedAdvantage (evalGroupOp inst.G)
          ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G q hq).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    calc
      ((2 * q : Nat) : Rat) *
          unsignedAdvantage (evalGroupOp inst.G) ((ddhHybridParamCombined inst.toHandle q hq).applyToAdversary D)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
        = ((ddhHybridParamFamily inst.toHandle q).weight : Rat) *
          unsignedAdvantage (evalGroupOp inst.G)
            (((ddhHybridParamFamily inst.toHandle q).combine (ddhHybridParamFamily_weightPos inst.toHandle q hq)).applyToAdversary D)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by rw [hWL]; rfl
      _ = (reductionFamilyWeightedAdvantage (evalGroupOp inst.G) (ddhHybridParamFamily inst.toHandle q) D
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G)).abs := hL.symm
      _ = (reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
            (ddh_elGamal_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G q) D
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G)).abs := by rw [hWA]
      _ = ((ddh_elGamal_indCpaPub_family (Op := GroupOpSpec inst.G) inst.G q).weight : Rat) *
          unsignedAdvantage (evalGroupOp inst.G)
            ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G q hq).applyToAdversary D)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := hR
      _ = ((2 * q : Nat) : Rat) *
          unsignedAdvantage (evalGroupOp inst.G)
            ((ddh_elGamal_indCpaPub_red (Op := GroupOpSpec inst.G) inst.G q hq).applyToAdversary D)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by rw [hWR]
  have hne : ((2 * q : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.mul_pos (Nat.zero_lt_succ 1) hq)
  grind

private theorem ddhHybridParam_initCost_sound (q : Nat) (ctx : GroupHandle) :
    ∀ idx : Fin (ddhHybridParamFamily ctx q).weight,
      AdversaryCostLe (groupATCostModel ctx.G) ⟨0, 0⟩
        ((ddhHybridParamFamily ctx q).select idx).red.initialState := by
  have h1 : ∀ (i : Fin q) (b : Bool),
      AdversaryCostLe (groupATCostModel ctx.G) ⟨0, 0⟩ (ddhHybridParamStepRed ctx q i b).initialState :=
    fun _ _ => by
      dsimp only [ddhHybridParamStepRed]
      exact AdversaryCostLe.pure 0
  refine reductionFamily_family_initCost (fun i => ?_)
  exact reductionFamily_append_initCost
    (reductionFamily_single_initCost (h1 i false))
    (reductionFamily_single_initCost (h1 i true))

private theorem ddhHybridParam_stepCost_sound (q : Nat) (ctx : GroupHandle) :
    ∀ (idx : Fin (ddhHybridParamFamily ctx q).weight) q₂,
      ReductionCostLe (groupATCostModel ctx.G) ⟨73, 135⟩
        (((ddhHybridParamFamily ctx q).select idx).red.queries q₂) := by
  have hstep : ∀ (i : Fin q) (b : Bool) q₂,
      ReductionCostLe (groupATCostModel ctx.G) ⟨73, 135⟩ ((ddhHybridParamStepRed ctx q i b).queries q₂) := by
    intro i b q₂
    cases q₂ with
    | inl u =>
      dsimp only [ddhHybridParamStepRed]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind (reductionCostLe_query ()) fun _ => ReductionCostLe.pure _) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
    | inr p =>
      dsimp only [ddhHybridParamStepRed, ReductionComp.groupPow, ReductionComp.groupMul]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind reductionCostLe_get fun cnt =>
         ReductionCostLe.bind (reductionCostLe_set (cnt + 1)) fun _ =>
         ReductionCostLe.bind (reductionCostLe_query ()) fun t =>
         (by
           by_cases hlt : cnt < i.val
           · simp only [hlt, ↓reduceIte]
             refine ReductionCostLe.mono
               (ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun r =>
                ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow ctx.gen r.val)) fun c₁ =>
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
                 (ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun r =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow ctx.gen r.val)) fun c₁ =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow t.1 r.val)) fun shared =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul p.1 shared)) fun c₂ =>
                  ReductionCostLe.pure (c₁, c₂)) ?_
               dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
               exact ⟨by omega, by omega⟩
           : ReductionCostLe (groupATCostModel ctx.G) ⟨70, 132⟩ _)) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
  refine reductionFamily_family_stepCost (fun i => ?_)
  exact reductionFamily_append_stepCost
    (reductionFamily_single_stepCost (hstep i false))
    (reductionFamily_single_stepCost (hstep i true))

/-- **Verified Parametric Submission 2A (Hybrid)**: Weight-`2q` compositional hybrid ElGamal
`IND-CPA-Pub` submission over opaque `GroupHandle` (`statLoss = 0`, `initCost = ⟨0, 0⟩`,
`stepCost = ⟨73, 135⟩` = `2 pow + 1 mul + 1 rand + 1 oracle + 1 read + 1 write` per query). -/
def elGamalHybridParamSubmission (q : Nat) (hq : 0 < q) :
    ParametricIndSubmission (elGamalParamChallenge q) where
  name           := "ElGamal Hybrid (2q)"
  family ctx     := ddhHybridParamFamily ctx q
  weight         := 2 * q
  weightPos      := Nat.mul_pos (Nat.zero_lt_succ 1) hq
  weight_eq ctx  := ddhHybridParamFamily_weight ctx q
  statLoss _     := 0
  statLossNonneg _ := by grind
  soundness inst D hD := by
    letI := inst.grp.toFiniteCyclicGroup
    have h := ddh_elGamal_indCpaPub_security (evalOp := evalGroupOp inst.G) inst.G q hq D hD
    have heq := ddhHybridParam_unsignedAdvantage_eq inst q hq D
    dsimp only [elGamalParamChallenge, IndCpaPub, DecisionalDH]
    change unsignedAdvantage (evalGroupOp inst.G) D _ _ ≤
      ((2 * q : Nat) : Rat) *
        unsignedAdvantage (evalGroupOp inst.G)
          ((ddhHybridParamCombined inst.toHandle q hq).applyToAdversary D) _ _ + 0
    rw [heq, Rat.add_zero]
    exact h
  initCost       := ⟨0, 0⟩
  stepCost       := ⟨73, 135⟩
  initCost_sound := ddhHybridParam_initCost_sound q
  stepCost_sound := ddhHybridParam_stepCost_sound q

/-- **Leaderboard Theorem 2 (Genuine Machine-Checked Pareto Frontier)**:
for every `inst : PrimeGroupInst` and every `q ≥ 2`, **neither** the strictly parametric Hybrid
weight-`2q` submission nor the strictly parametric Tight weight-`2` submission Pareto-dominates
the other:
- Hybrid has strictly smaller `statLoss` (`0 < 1/|G|`) and strictly smaller `totalOverheadAT`
  (`⟨2 + 73q, 2 + 135q⟩ < ⟨3 + 145q, 3 + 267q⟩`),
- Tight has strictly smaller tightness `weight` (`2 < 2q`).
Both submissions are therefore Pareto-optimal! -/
theorem elGamalLeaderboard_pareto_frontier (inst : PrimeGroupInst) (q : Nat) (hq : 2 ≤ q) :
    let mHybrid := (elGamalHybridParamSubmission q (by omega)).metrics inst
    let mTight  := (elGamalTightParamSubmission q).metrics inst
    mHybrid.dominates mTight = false ∧
    mTight.dominates mHybrid = false ∧
    mHybrid.isParetoOptimal [mHybrid, mTight] = true ∧
    mTight.isParetoOptimal [mHybrid, mTight] = true := by
  intro mHybrid mTight
  have hWh : mHybrid.weight = 2 * q := ddhHybridParamFamily_weight inst.toHandle q
  have hWt : mTight.weight = 2 := rfl
  have hSh : mHybrid.statLoss = 0 := rfl
  have hSt : mTight.statLoss = (1 : Rat) / (inst.grp.order : Rat) := rfl
  have hStPos : (0 : Rat) < (1 : Rat) / (inst.grp.order : Rat) := by
    have hordPos : (0 : Rat) < (inst.grp.order : Rat) := by
      have hne := rat_natCast_ne_zero inst.grp.order_pos
      have hnn := rat_natCast_nonneg inst.grp.order
      grind
    rw [Rat.div_def]
    have hinv : (0 : Rat) < ((inst.grp.order : Rat))⁻¹ := by
      have hnn := rat_inv_nonneg (Rat.le_of_lt hordPos)
      have hne0 : ((inst.grp.order : Rat))⁻¹ ≠ 0 := by
        intro hz
        have h1 : (inst.grp.order : Rat) * ((inst.grp.order : Rat))⁻¹ = 1 :=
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

/-! ## 4. Parametric Scheme-Design Challenges & Memory-Tightness Leaderboard -/

/-- Objective 6-axis metrics for a verified **scheme + reduction** submission to a
`ParametricSchemeChallenge`:
1. `schemeOpCost` — per-encryption operational `ATCost` of the submitted scheme itself,
2. `bandwidth` — ciphertext size in abstract group elements / blocks,
3. `weight` — tightness loss factor `W`,
4. `statLoss` — additive statistical loss `δ`,
5. `totalOverheadAT` — memory-aware Bernstein–Lange reduction overhead via `ATCost.withMemory`,
6. `peakMem` — certified peak reduction state memory in machine words. -/
structure SchemeSubmissionMetrics where
  /-- Human-readable label for the scheme + proof submission. -/
  name            : String
  /-- Operational `ATCost` of one encryption call under the submitted scheme. -/
  schemeOpCost    : ATCost
  /-- Ciphertext bandwidth (in abstract group elements / bitstring blocks). -/
  bandwidth       : Nat
  /-- Reduction tightness multiplier `W`. -/
  weight          : Nat
  /-- Additive statistical loss `δ`. -/
  statLoss        : Rat
  /-- Memory-aware Bernstein–Lange reduction overhead (`ATCost.withMemory`). -/
  totalOverheadAT : ATCost
  /-- Certified peak reduction state memory in machine words. -/
  peakMem         : Nat
  deriving Repr

/-- 6-axis Pareto dominance: `m₁` dominates `m₂` iff `m₁` is at least as good as `m₂` on ALL six
axes (`schemeOpCost`, `bandwidth`, `weight`, `statLoss`, `totalOverheadAT`, `peakMem`) and
strictly better on at least one! -/
def SchemeSubmissionMetrics.dominates (m₁ m₂ : SchemeSubmissionMetrics) : Bool :=
  let leAll :=
    decide (m₁.schemeOpCost.area ≤ m₂.schemeOpCost.area) &&
    decide (m₁.schemeOpCost.time ≤ m₂.schemeOpCost.time) &&
    decide (m₁.bandwidth ≤ m₂.bandwidth) &&
    decide (m₁.weight ≤ m₂.weight) &&
    decide (m₁.statLoss ≤ m₂.statLoss) &&
    decide (m₁.totalOverheadAT.area ≤ m₂.totalOverheadAT.area) &&
    decide (m₁.totalOverheadAT.time ≤ m₂.totalOverheadAT.time) &&
    decide (m₁.peakMem ≤ m₂.peakMem)
  let ltAny :=
    decide (m₁.schemeOpCost.area < m₂.schemeOpCost.area) ||
    decide (m₁.schemeOpCost.time < m₂.schemeOpCost.time) ||
    decide (m₁.bandwidth < m₂.bandwidth) ||
    decide (m₁.weight < m₂.weight) ||
    decide (m₁.statLoss < m₂.statLoss) ||
    decide (m₁.totalOverheadAT.area < m₂.totalOverheadAT.area) ||
    decide (m₁.totalOverheadAT.time < m₂.totalOverheadAT.time) ||
    decide (m₁.peakMem < m₂.peakMem)
  leAll && ltAny

/-- A scheme submission `m` is Pareto-optimal in `board` iff no entry in `board` dominates it. -/
def SchemeSubmissionMetrics.isParetoOptimal (m : SchemeSubmissionMetrics)
    (board : List SchemeSubmissionMetrics) : Bool :=
  !(board.any fun other => other.dominates m)

/-- Compute the 6-axis Pareto frontier of a list of scheme submissions. -/
def schemeParetoFrontier (board : List SchemeSubmissionMetrics) : List SchemeSubmissionMetrics :=
  board.filter fun m => m.isParetoOptimal board

/-- Bernstein–Lange cost-ratio estimate for a scheme submission given a hypothetical target attacker
with `AT` cost `advAT` and advantage `epsAdv`. -/
def SchemeSubmissionMetrics.blCostRatio (m : SchemeSubmissionMetrics)
    (advAT : ATCost) (epsAdv : Rat) : Option Rat :=
  if epsAdv ≤ m.statLoss then none
  else
    let num := ((advAT.area + m.totalOverheadAT.area : Nat) : Rat) *
               ((advAT.time + m.totalOverheadAT.time : Nat) : Rat) *
               (m.weight : Rat)
    let den := epsAdv - m.statLoss
    some (num / den)

/-- Format a human-readable 6-axis scheme-design leaderboard table showing scheme cost, bandwidth,
tightness, statistical loss, memory-aware reduction overhead, peak memory words, and Pareto status. -/
def renderSchemeLeaderboard (title : String) (board : List SchemeSubmissionMetrics) : String :=
  let header :=
    s!"=== Scheme-Design Leaderboard: {title} ===\n" ++
    "Submission                    | Scheme(A,T) | BW | W    | StatLoss     | RedAT(A,T)        | Mem | Pareto\n" ++
    "------------------------------+-------------+----+------+--------------+-------------------+-----+-------"
  let pad (s : String) (w : Nat) : String :=
    if s.length ≥ w then s else s ++ String.ofList (List.replicate (w - s.length) ' ')
  let row (m : SchemeSubmissionMetrics) : String :=
    let scStr  := s!"({m.schemeOpCost.area},{m.schemeOpCost.time})"
    let atStr  := s!"({m.totalOverheadAT.area},{m.totalOverheadAT.time})"
    let parStr := if m.isParetoOptimal board then "YES *" else "dom."
    s!"{pad m.name 29} | {pad scStr 11} | {pad (toString m.bandwidth) 2} | {pad (toString m.weight) 4} | {pad (toString m.statLoss) 12} | {pad atStr 17} | {pad (toString m.peakMem) 3} | {parStr}"
  String.intercalate "\n" (header :: board.map row)

/-- **Strictly Parametric Scheme-Design Challenge (`ParametricSchemeChallenge`)**:
challenges contestants to design **both** a cryptographic scheme (using ONLY the opaque handle
`Ctx` and metered primitive operations `Op`) AND a constructive reduction from a fixed assumption
`assumption`, verified simultaneously for:
1. Functional correctness (`schemeCorrect`),
2. Metered scheme operational cost (`schemeCostBound`) and **type-enforced** `schemeBandwidth`,
3. Constructive security soundness across **every** concrete `Inst`,
4. Metered reduction compute overhead (`initCost`, `stepCost`),
5. Certified peak state memory (`PeakStateLeBounded` in words) measured solely by the **trusted**
   `StateShape` universe (`StateAtom`, `stateAtomType`, `stateAtomWords`) and billed into
   `ATCost.withMemory`! -/
structure ParametricSchemeChallenge : Type 2 where
  /-- Human-readable challenge title. -/
  title           : String
  /-- Opaque handle type visible to both submitted schemes and reduction programs. -/
  Ctx             : Type 1
  /-- Semantic instantiation type visible only to correctness and soundness proofs. -/
  Inst            : Type 1
  /-- Forgetful projection erasing concrete implementations from `Inst` to `Ctx`. -/
  toHandle        : Inst → Ctx
  /-- Query index type for metered primitive operations `Op`. -/
  OpI             : Ctx → Type
  /-- Metered primitive operation oracle signature. -/
  Op              : (ctx : Ctx) → OracleSpec (OpI ctx)
  /-- Semantic evaluator for `Op` given a concrete `Inst`. -/
  evalOp          : (inst : Inst) → OpEval (Op (toHandle inst))
  /-- Query index type for the underlying hard assumption. -/
  IA              : Ctx → Type
  /-- Oracle specification for the underlying hard assumption. -/
  OA              : (ctx : Ctx) → OracleSpec (IA ctx)
  /-- Underlying hard indistinguishability assumption for each concrete `Inst`. -/
  assumption      : (inst : Inst) → IndGame (OA (toHandle inst))
  /-- Parametric scheme representation type over opaque handle `ctx`. -/
  SchemeType      : Ctx → Type
  /-- Query index type for the target scheme security game (may depend on `sch`, e.g., its ciphertext type). -/
  IT              : (ctx : Ctx) → SchemeType ctx → Type
  /-- Target security game oracle specification (may depend on `sch`, e.g., type-indexed ciphertext length). -/
  OT              : (ctx : Ctx) → (sch : SchemeType ctx) → OracleSpec (IT ctx sch)
  /-- Target security game instantiated with a submitted scheme on concrete `inst`. -/
  targetGame      : (inst : Inst) → (sch : SchemeType (toHandle inst)) → IndGame (OT (toHandle inst) sch)
  /-- Functional correctness predicate for a submitted scheme on concrete `inst`. -/
  schemeCorrect   : (inst : Inst) → SchemeType (toHandle inst) → Prop
  /-- Honest operational cost certification predicate for a submitted scheme. -/
  schemeCostBound : (ctx : Ctx) → SchemeType ctx → ATCost → Prop
  /-- Trusted ciphertext bandwidth extractor (derived directly from the scheme's ciphertext type!). -/
  schemeBandwidth : (ctx : Ctx) → SchemeType ctx → Nat
  /-- Honest `ATCost` model billing primitive operations `Op`, oracle calls, randomness, and state. -/
  costModel       : (ctx : Ctx) → CostModel (OpI ctx) (IA ctx) ATCost
  /-- Trusted atomic carrier index for `StateShape` reduction memory accounting. -/
  StateAtom       : Ctx → Type
  /-- Concrete Lean type for each trusted state atom. -/
  stateAtomType   : (ctx : Ctx) → StateAtom ctx → Type
  /-- Trusted word-count footprint for each state atom (cannot be overridden by submissions!). -/
  stateAtomWords  : (ctx : Ctx) → StateAtom ctx → Nat
  /-- Query budget `q` for target adversaries. -/
  queryBound      : Nat

/-- A **machine-checked scheme + reduction submission** to a `ParametricSchemeChallenge`:
both the scheme AND the reduction program are strictly parametric over `ch.Ctx`, certified for
correctness, scheme cost, type-enforced ciphertext bandwidth, security soundness, compute overhead,
AND trusted `StateShape` peak state memory (`PeakStateLeBounded`)! -/
structure ParametricSchemeSubmission (ch : ParametricSchemeChallenge) : Type 2 where
  /-- Human-readable label for the submission. -/
  name             : String
  /-- Strictly parametric scheme program seeing ONLY opaque `ch.Ctx`. -/
  scheme           : (ctx : ch.Ctx) → ch.SchemeType ctx
  /-- Machine-checked functional correctness for EVERY concrete instantiation `inst`. -/
  correct          : ∀ inst : ch.Inst, ch.schemeCorrect inst (scheme (ch.toHandle inst))
  /-- Certified per-encryption operational `ATCost` of the scheme. -/
  schemeOpCost     : ATCost
  /-- Machine-checked proof that `scheme` satisfies `schemeOpCost` for EVERY `ctx`. -/
  schemeCost_sound : ∀ ctx : ch.Ctx, ch.schemeCostBound ctx (scheme ctx) schemeOpCost
  /-- Certified ciphertext bandwidth derived from `ch.schemeBandwidth`. -/
  bandwidth        : Nat
  /-- Proof that `ch.schemeBandwidth ctx (scheme ctx) = bandwidth` for EVERY `ctx`. -/
  bandwidth_eq     : ∀ ctx : ch.Ctx, ch.schemeBandwidth ctx (scheme ctx) = bandwidth
  /-- Strictly parametric reduction family seeing ONLY opaque `ch.Ctx`. -/
  family           : (ctx : ch.Ctx) → ReductionFamily (ch.Op ctx) (ch.OA ctx) (ch.OT ctx (scheme ctx))
  /-- Uniform integer weight `W > 0`. -/
  weight           : Nat
  /-- Proof that `weight > 0`. -/
  weightPos        : 0 < weight
  /-- Proof that `(family ctx).weight = weight` for EVERY `ctx`. -/
  weight_eq        : ∀ ctx : ch.Ctx, (family ctx).weight = weight
  /-- Additive statistical loss `δ(inst)` for each concrete instantiation `inst`. -/
  statLoss         : ch.Inst → Rat
  /-- Proof that `0 ≤ statLoss inst`. -/
  statLossNonneg   : ∀ inst : ch.Inst, 0 ≤ statLoss inst
  /-- Machine-checked universal security bound for EVERY `inst` and EVERY `q`-query adversary `D`. -/
  soundness        : ∀ (inst : ch.Inst)
      (D : AdversaryComp (ch.Op (ch.toHandle inst)) (ch.OT (ch.toHandle inst) (scheme (ch.toHandle inst))) Bool),
      AdversaryQueryLe (.ofNat ch.queryBound) D →
      unsignedAdvantage (ch.evalOp inst) D
        (ch.targetGame inst (scheme (ch.toHandle inst))).left
        (ch.targetGame inst (scheme (ch.toHandle inst))).right ≤
      (weight : Rat) *
        unsignedAdvantage (ch.evalOp inst)
          (((family (ch.toHandle inst)).combine
            (by rw [weight_eq]; exact weightPos)).applyToAdversary D)
          (ch.assumption inst).left (ch.assumption inst).right +
      statLoss inst
  /-- Certified per-branch initialization compute cost. -/
  initCost         : ATCost
  /-- Certified per-query step compute cost. -/
  stepCost         : ATCost
  /-- Machine-checked proof of `initCost` for EVERY `ctx` and branch. -/
  initCost_sound   : ∀ (ctx : ch.Ctx) (idx : Fin (family ctx).weight),
      AdversaryCostLe (ch.costModel ctx) initCost ((family ctx).select idx).red.initialState
  /-- Machine-checked proof of `stepCost` for EVERY `ctx`, branch, and query. -/
  stepCost_sound   : ∀ (ctx : ch.Ctx) (idx : Fin (family ctx).weight) (q₂ : ch.IT ctx (scheme ctx)),
      ReductionCostLe (ch.costModel ctx) stepCost (((family ctx).select idx).red.queries q₂)
  /-- Declared shape of each branch's reduction state within the trusted `StateShape` universe. -/
  stateShape       : ∀ (ctx : ch.Ctx), Fin (family ctx).weight → StateShape (ch.StateAtom ctx)
  /-- Proof that each branch's actual `stateType` equals `(stateShape ctx idx).toType`. -/
  stateType_eq     : ∀ (ctx : ch.Ctx) (idx : Fin (family ctx).weight),
      ((family ctx).select idx).red.stateType = (stateShape ctx idx).toType (ch.stateAtomType ctx)
  /-- Certified peak state memory (in words) across all `ch.queryBound` queries. -/
  peakMem          : Nat
  /-- Machine-checked `PeakStateLeBounded` certificate measured solely by trusted `StateShape.words`! -/
  peakMem_sound    : ∀ (ctx : ch.Ctx) (idx : Fin (family ctx).weight),
      ∃ peakAt : Nat → Nat,
        peakAt ch.queryBound ≤ peakMem ∧
        Nonempty (((family ctx).select idx).red.PeakStateLeBounded
          (fun s => (stateShape ctx idx).words (ch.stateAtomWords ctx) ((stateType_eq ctx idx) ▸ s))
          peakAt)

/-- Extract objective 6-axis `SchemeSubmissionMetrics` from a verified `ParametricSchemeSubmission`
on a concrete instantiation `inst`, billing persistent state memory via `ATCost.withMemory`. -/
def ParametricSchemeSubmission.metrics {ch : ParametricSchemeChallenge}
    (sub : ParametricSchemeSubmission ch) (inst : ch.Inst) : SchemeSubmissionMetrics :=
  let combOverhead : ATCost := if sub.weight > 1 then ⟨2, 2⟩ else ⟨0, 0⟩
  let q := ch.queryBound
  let baseOverhead : ATCost :=
    ⟨combOverhead.area + sub.initCost.area + q * sub.stepCost.area,
     combOverhead.time + sub.initCost.time + q * sub.stepCost.time⟩
  { name            := sub.name
    schemeOpCost    := sub.schemeOpCost
    bandwidth       := sub.bandwidth
    weight          := sub.weight
    statLoss        := sub.statLoss inst
    totalOverheadAT := baseOverhead.withMemory sub.peakMem
    peakMem         := sub.peakMem }

/-! ### 4A. Live Scheme-Design Leaderboard: `DDH → IND-CPA-Pub` Public-Key Encryption Design -/

/-- Pack a group pair `(c₁, c₂) : G × G` into a length-2 group vector `Fin 2 → G`. -/
def pairToFin2 {G : Type} (c : G × G) : Fin 2 → G :=
  fun i => if i.val = 0 then c.1 else c.2

/-- Unpack a length-2 group vector `Fin 2 → G` into a group pair `(v 0, v 1) : G × G`. -/
def fin2ToPair {G : Type} (v : Fin 2 → G) : G × G :=
  (v ⟨0, Nat.zero_lt_succ 1⟩, v ⟨1, Nat.lt_succ_self 1⟩)

/-- Strictly parametric group-based public-key encryption scheme over opaque `GroupHandle`:
`keygen`, `encrypt`, and `decrypt` are explicit `Comp` programs using ONLY `GroupOpSpec ctx.G`,
and `ctLen` is **type-enforced** as the exact ciphertext vector length `Fin ctLen → ctx.G`
so submissions cannot misreport ciphertext bandwidth! -/
structure GroupPubEncScheme (ctx : GroupHandle) where
  /-- Type-enforced ciphertext bandwidth in group elements (`encrypt` returns `Fin ctLen → ctx.G`). -/
  ctLen   : Nat
  /-- Deterministic key-generation program given secret randomness `kr : Fin ctx.order`. -/
  keygen  : Fin ctx.order → AdversaryComp (GroupOpSpec ctx.G) EmptySpec (ctx.G × Fin ctx.order)
  /-- Deterministic encryption program given `(pk, msg, er)` returning `Fin ctLen → ctx.G`. -/
  encrypt : ctx.G → ctx.G → Fin ctx.order → AdversaryComp (GroupOpSpec ctx.G) EmptySpec (Fin ctLen → ctx.G)
  /-- Deterministic decryption program given `(sk, ct)` recovering `Option ctx.G`. -/
  decrypt : Fin ctx.order → (Fin ctLen → ctx.G) → AdversaryComp (GroupOpSpec ctx.G) EmptySpec (Option ctx.G)

/-- Randomized encryption program sampling `er ← Fin ctx.order` and invoking `sch.encrypt`,
used to meter the full per-encryption `ATCost` (including randomness generation). -/
def GroupPubEncScheme.encryptRand {ctx : GroupHandle} (sch : GroupPubEncScheme ctx)
    (pk m : ctx.G) : AdversaryComp (GroupOpSpec ctx.G) EmptySpec (Fin sch.ctLen → ctx.G) :=
  (Comp.call (AdversaryEffect.rand (.uniformFin ctx.order ctx.orderPos)) Comp.pure).bind
    (fun r => sch.encrypt pk m r)

/-- Pure deterministic evaluator for `AdversaryComp (GroupOpSpec inst.G) EmptySpec α`. -/
def evalGroupCompDet (inst : PrimeGroupInst) {α : Type} :
    AdversaryComp (GroupOpSpec inst.G) EmptySpec α → α
  | .pure a => a
  | .call (.op p) k =>
    letI := inst.grp.toFiniteCyclicGroup
    evalGroupCompDet inst (k (evalGroupOp inst.G p))
  | .call (.oracle q) _ => Empty.elim q
  | .call (.rand (.uniformFin _ hn)) k => evalGroupCompDet inst (k ⟨0, hn⟩)

/-- Evaluate a `GroupPubEncScheme` under a concrete `PrimeGroupInst` into a semantic `PubEnc`. -/
def GroupPubEncScheme.toPubEnc (inst : PrimeGroupInst)
    (sch : GroupPubEncScheme inst.toHandle) :
    PubEnc inst.G (Fin inst.grp.order) inst.G (Fin inst.grp.order) (Fin inst.grp.order)
      (Fin sch.ctLen → inst.G) where
  keygen kr   := evalGroupCompDet inst (sch.keygen kr)
  enc pk m er := evalGroupCompDet inst (sch.encrypt pk m er)
  dec sk c    := evalGroupCompDet inst (sch.decrypt sk c)

/-- Functional correctness of a `PubEnc` scheme: decrypting any honestly encrypted message
recovers `some m`. -/
def pubEncCorrect {PK SK M KR ER C : Type} (E : PubEnc PK SK M KR ER C) : Prop :=
  ∀ (kr : KR) (er : ER) (m : M),
    let (pk, sk) := E.keygen kr
    E.dec sk (E.enc pk m er) = some m

/-- Functional correctness of ElGamal over every `FiniteCyclicGroup G`. -/
theorem elGamal_correct (G : Type) [grp : FiniteCyclicGroup G] :
    pubEncCorrect (elGamal G) := by
  intro kr er m
  dsimp only [elGamal]
  congr 1
  rw [grp.pow_mul, grp.pow_mul, Nat.mul_comm er.val kr.val, grp.mul_assoc]
  have hcancel : grp.mul (grp.pow grp.gen (kr.val * er.val))
      (grp.inv (grp.pow grp.gen (kr.val * er.val))) = grp.one := by
    rw [grp.mul_comm, grp.inv_mul]
  rw [hcancel, grp.mul_comm, grp.one_mul]

/-- Honest `ATCost` model for metering scheme programs over `GroupOpSpec G` (matching
`groupATCostModel`: `pow = ⟨32, 64⟩`, `mul = ⟨4, 2⟩`, `inv = ⟨4, 2⟩`, `rand = ⟨2, 2⟩`). -/
def groupSchemeATCostModel (G : Type) : CostModel (GroupOpIdx G) Empty ATCost where
  oracleCost e := Empty.elim e
  randCost _   := ⟨2, 2⟩
  opCost
    | .mul _ _ => ⟨4, 2⟩
    | .pow _ _ => ⟨32, 64⟩
    | .inv _   => ⟨4, 2⟩
  readCost     := ⟨1, 1⟩
  writeCost    := ⟨1, 1⟩

/-- Helper: invoke an opaque `GroupOpIdx` operation inside `AdversaryComp (GroupOpSpec G) EmptySpec`. -/
private def advGroupOp {G : Type} (p : GroupOpIdx G) :
    AdversaryComp (GroupOpSpec G) EmptySpec G :=
  Comp.call (AdversaryEffect.op p) Comp.pure

/-- Strictly parametric ElGamal public-key encryption scheme written solely over `GroupHandle`
and `GroupOpSpec ctx.G` (`1 rand + 2 pow + 1 mul` → `schemeOpCost = ⟨70, 132⟩`, type-enforced
ciphertext length `ctLen = 2` returning `Fin 2 → ctx.G`). -/
def elGamalParamScheme (ctx : GroupHandle) : GroupPubEncScheme ctx where
  ctLen := 2
  keygen sk :=
    (advGroupOp (GroupOpIdx.pow ctx.gen sk.val)).bind fun pk =>
      Comp.pure (pk, sk)
  encrypt pk m r :=
    (advGroupOp (GroupOpIdx.pow ctx.gen r.val)).bind fun c₁ =>
    (advGroupOp (GroupOpIdx.pow pk r.val)).bind fun shared =>
    (advGroupOp (GroupOpIdx.mul m shared)).bind fun c₂ =>
      Comp.pure (pairToFin2 (c₁, c₂))
  decrypt sk c :=
    let p := fin2ToPair c
    (advGroupOp (GroupOpIdx.pow p.1 sk.val)).bind fun shared =>
    (advGroupOp (GroupOpIdx.inv shared)).bind fun invShared =>
    (advGroupOp (GroupOpIdx.mul p.2 invShared)).bind fun m =>
      Comp.pure (some m)

/-- Functional correctness of `elGamalParamScheme` over every concrete `PrimeGroupInst`. -/
theorem elGamalParamScheme_correct (inst : PrimeGroupInst) :
    pubEncCorrect ((elGamalParamScheme inst.toHandle).toPubEnc inst) := by
  letI := inst.grp.toFiniteCyclicGroup
  intro kr er m
  simpa [elGamalParamScheme, GroupPubEncScheme.toPubEnc, evalGroupCompDet,
    advGroupOp, evalGroupOp, pairToFin2, fin2ToPair, elGamal, Comp.bind]
    using elGamal_correct inst.G kr er m

/-- Metered per-encryption cost of `elGamalParamScheme`: `⟨70, 132⟩` (`1 rand + 2 pow + 1 mul`). -/
private theorem elGamalParamScheme_cost_sound (ctx : GroupHandle) :
    ∀ pk m, AdversaryCostLe (groupSchemeATCostModel ctx.G) ⟨70, 132⟩
      ((elGamalParamScheme ctx).encryptRand pk m) := by
  intro pk m
  have hrand : AdversaryCostLe (groupSchemeATCostModel ctx.G) ⟨2, 2⟩
      (Comp.call (AdversaryEffect.rand (.uniformFin ctx.order ctx.orderPos)) Comp.pure :
        AdversaryComp (GroupOpSpec ctx.G) EmptySpec (Fin ctx.order)) := by
    refine AdversaryCostLe.mono (AdversaryCostLe.call (M := groupSchemeATCostModel ctx.G)
      (Op := GroupOpSpec ctx.G) (O := EmptySpec)
      (AdversaryEffect.rand (.uniformFin ctx.order ctx.orderPos)) Comp.pure
      (fun _ => AdversaryCostLe.pure _)) ?_
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hpow : ∀ (base : ctx.G) (exp : Nat),
      AdversaryCostLe (groupSchemeATCostModel ctx.G) ⟨32, 64⟩ (advGroupOp (GroupOpIdx.pow base exp)) := by
    intro base exp
    refine AdversaryCostLe.mono (AdversaryCostLe.call (M := groupSchemeATCostModel ctx.G)
      (AdversaryEffect.op (GroupOpIdx.pow base exp)) Comp.pure
      (fun _ => AdversaryCostLe.pure _)) ?_
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have hmul : ∀ (a b : ctx.G),
      AdversaryCostLe (groupSchemeATCostModel ctx.G) ⟨4, 2⟩ (advGroupOp (GroupOpIdx.mul a b)) := by
    intro a b
    refine AdversaryCostLe.mono (AdversaryCostLe.call (M := groupSchemeATCostModel ctx.G)
      (AdversaryEffect.op (GroupOpIdx.mul a b)) Comp.pure
      (fun _ => AdversaryCostLe.pure _)) ?_
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  dsimp only [GroupPubEncScheme.encryptRand, elGamalParamScheme]
  refine AdversaryCostLe.mono
    (AdversaryCostLe.bind hrand fun r =>
     AdversaryCostLe.bind (hpow ctx.gen r.val) fun c₁ =>
     AdversaryCostLe.bind (hpow pk r.val) fun shared =>
     AdversaryCostLe.bind (hmul m shared) fun c₂ =>
     AdversaryCostLe.pure (pairToFin2 (c₁, c₂))) ?_
  dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero]
  exact ⟨by omega, by omega⟩

/-- **Live Scheme-Design Challenge**: design a parametric group PKE scheme + constructive
`DDH → IND-CPA-Pub` security proof, ranked on all 6 axes (`schemeOpCost`, type-enforced `ctLen`
bandwidth, `weight`, `statLoss`, memory-aware `totalOverheadAT`, and trusted `StateShape` `peakMem`)! -/
def ddhPubEncSchemeChallenge (q : Nat) : ParametricSchemeChallenge where
  title           := s!"DDH → IND-CPA-Pub PKE Scheme Design (q = {q})"
  Ctx             := GroupHandle
  Inst            := PrimeGroupInst
  toHandle        := PrimeGroupInst.toHandle
  OpI ctx         := GroupOpIdx ctx.G
  Op ctx          := GroupOpSpec ctx.G
  evalOp inst     := letI := inst.grp.toFiniteCyclicGroup; evalGroupOp inst.G
  IA _            := Unit
  OA ctx          := DDHSpec ctx.G
  assumption inst := letI := inst.grp.toFiniteCyclicGroup; DecisionalDH inst.G
  SchemeType ctx  := GroupPubEncScheme ctx
  IT ctx _        := Unit ⊕ (ctx.G × ctx.G)
  OT ctx sch      := PubLoRSpec ctx.G ctx.G (Fin sch.ctLen → ctx.G)
  targetGame inst sch :=
    letI := inst.grp.toFiniteCyclicGroup
    IndCpaPub (sch.toPubEnc inst)
  schemeCorrect inst sch := pubEncCorrect (sch.toPubEnc inst)
  schemeCostBound ctx sch c := ∀ pk m, AdversaryCostLe (groupSchemeATCostModel ctx.G) c (sch.encryptRand pk m)
  schemeBandwidth _ sch := sch.ctLen
  costModel ctx   := groupATCostModel ctx.G
  StateAtom _     := Unit
  stateAtomType ctx _ := ctx.G
  stateAtomWords _ _  := 1
  queryBound      := q

/-! ### 4B. Pure Ciphertext-Type Adapter (`G × G → Fin 2 → G`) & Zero-Memory Tight RSR -/

/-- Pure ciphertext post-processor mapping `PubLoRSpec` outputs `C₁ → C₂` on an `OracleReduction`
without altering `stateType`, `initialState`, compute cost, or memory footprint. -/
def OracleReduction.mapPubLoRCt {OpI I₁ PK M C₁ C₂ : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (f : C₁ → C₂) (r : OracleReduction Op O₁ (PubLoRSpec PK M C₁)) :
    OracleReduction Op O₁ (PubLoRSpec PK M C₂) where
  stateType    := r.stateType
  initialState := r.initialState
  queries q :=
    match q with
    | .inl () => r.queries (.inl ())
    | .inr p  => (r.queries (.inr p)).map f

/-- Lift a ciphertext output map `C₁ → C₂` across an `OrientedReduction`. -/
def OrientedReduction.mapPubLoRCt {OpI I₁ PK M C₁ C₂ : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (f : C₁ → C₂) (r : OrientedReduction Op O₁ (PubLoRSpec PK M C₁)) :
    OrientedReduction Op O₁ (PubLoRSpec PK M C₂) where
  red  := r.red.mapPubLoRCt f
  flip := r.flip

/-- Translate an adversary expecting `PubLoRSpec PK M C₂` into one querying `PubLoRSpec PK M C₁`
by applying `f : C₁ → C₂` to every encryption query response. -/
def pullBackPubLoRAdv {OpI PK M C₁ C₂ Out : Type} {Op : OracleSpec OpI}
    (f : C₁ → C₂) :
    AdversaryComp Op (PubLoRSpec PK M C₂) Out →
    AdversaryComp Op (PubLoRSpec PK M C₁) Out
  | .pure a => .pure a
  | .call (.op p) k => .call (.op p) (fun y => pullBackPubLoRAdv f (k y))
  | .call (.rand rd) k => .call (.rand rd) (fun x => pullBackPubLoRAdv f (k x))
  | .call (.oracle (.inl u)) k => .call (.oracle (.inl u)) (fun pk => pullBackPubLoRAdv f (k pk))
  | .call (.oracle (.inr p)) k => .call (.oracle (.inr p)) (fun c => pullBackPubLoRAdv f (k (f c)))

private theorem pullBackPubLoRAdv_queryLe {OpI PK M C₁ C₂ Out : Type} {Op : OracleSpec OpI}
    (f : C₁ → C₂) {q : ENat} {D : AdversaryComp Op (PubLoRSpec PK M C₂) Out}
    (hD : AdversaryQueryLe q D) :
    AdversaryQueryLe q (pullBackPubLoRAdv f D) := by
  induction hD with
  | pure a => exact Comp.QueryLe.pure a
  | callFree i k hfalse _ ih =>
    cases i with
    | op p => exact Comp.QueryLe.callFree _ _ rfl ih
    | rand rd => exact Comp.QueryLe.callFree _ _ rfl ih
    | oracle _ => cases hfalse
  | callCount i k htrue _ ih =>
    cases i with
    | op _ => cases htrue
    | rand _ => cases htrue
    | oracle oq =>
      cases oq with
      | inl u => exact Comp.QueryLe.callCount _ _ rfl ih
      | inr p => exact Comp.QueryLe.callCount _ _ rfl (fun c => ih (f c))
  | mono _ hle ih => exact Comp.QueryLe.mono ih hle

private theorem mapPubLoRCt_liftAdversary {OpI I₁ PK M C₁ C₂ Out : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (f : C₁ → C₂) (r : OracleReduction Op O₁ (PubLoRSpec PK M C₁))
    (D : AdversaryComp Op (PubLoRSpec PK M C₂) Out) :
    (r.mapPubLoRCt f).liftAdversary D = r.liftAdversary (pullBackPubLoRAdv f D) := by
  induction D with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | op p =>
      simp only [OracleReduction.liftAdversary, pullBackPubLoRAdv]
      congr 1; funext y; exact ih y
    | rand rd =>
      simp only [OracleReduction.liftAdversary, pullBackPubLoRAdv]
      congr 1; funext x; exact ih x
    | oracle oq =>
      cases oq with
      | inl u =>
        simp only [OracleReduction.liftAdversary, OracleReduction.mapPubLoRCt, pullBackPubLoRAdv]
        congr 1; funext pk; exact ih pk
      | inr p =>
        simp only [OracleReduction.liftAdversary, OracleReduction.mapPubLoRCt, pullBackPubLoRAdv,
          Comp.map, Comp.bind_assoc, Comp.pure_bind]
        congr 1; funext c; exact ih (f c)

private theorem mapPubLoRCt_applyToAdversary {OpI I₁ PK M C₁ C₂ Out : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (f : C₁ → C₂) (r : OracleReduction Op O₁ (PubLoRSpec PK M C₁))
    (D : AdversaryComp Op (PubLoRSpec PK M C₂) Out) :
    (r.mapPubLoRCt f).applyToAdversary D = r.applyToAdversary (pullBackPubLoRAdv f D) := by
  simp only [OracleReduction.applyToAdversary, OracleReduction.applyToAdversaryWithState]
  rw [mapPubLoRCt_liftAdversary]
  rfl

private theorem elGamalParamScheme_run_eq (inst : PrimeGroupInst) (b : Bool)
    (D : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (Fin 2 → inst.G)) Bool) :
    letI := inst.grp.toFiniteCyclicGroup
    AdversaryComp.run (evalGroupOp inst.G) D
      (PubEnc.indCpaPubOracle ((elGamalParamScheme inst.toHandle).toPubEnc inst) b) =
    AdversaryComp.run (evalGroupOp inst.G) (pullBackPubLoRAdv pairToFin2 D)
      (PubEnc.indCpaPubOracle (elGamal inst.G) b) := by
  letI := inst.grp.toFiniteCyclicGroup
  have hstate : ∀ (c : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (Fin 2 → inst.G)) Bool)
      (pk : inst.G),
      OracleReduction.evalAdversaryState (evalGroupOp inst.G)
        (PubEnc.indCpaPubOracle ((elGamalParamScheme inst.toHandle).toPubEnc inst) b).queries c pk =
      OracleReduction.evalAdversaryState (evalGroupOp inst.G)
        (PubEnc.indCpaPubOracle (elGamal inst.G) b).queries (pullBackPubLoRAdv pairToFin2 c) pk := by
    intro c pk
    induction c generalizing pk with
    | pure a => rfl
    | call i k ih =>
      cases i with
      | op p => exact ih (evalGroupOp inst.G p) pk
      | rand rd =>
        simp only [OracleReduction.evalAdversaryState, pullBackPubLoRAdv]
        apply congrArg (Dist.bind (RandSpec.toDist rd))
        funext x; exact ih x pk
      | oracle oq =>
        cases oq with
        | inl u =>
          cases u
          simp only [OracleReduction.evalAdversaryState, pullBackPubLoRAdv, PubEnc.indCpaPubOracle,
            Dist.pure_bind]
          exact ih pk pk
        | inr p =>
          simp only [OracleReduction.evalAdversaryState, pullBackPubLoRAdv, PubEnc.indCpaPubOracle,
            elGamalParamScheme, GroupPubEncScheme.toPubEnc, evalGroupCompDet, advGroupOp,
            evalGroupOp, elGamal, Comp.bind, Dist.map, Dist.bind_assoc, Dist.pure_bind]
          apply congrArg (Dist.bind (ComputableSample.uniformDist (Fin inst.grp.order)))
          funext er
          cases b <;> exact ih _ pk
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    Dist.map_bind]
  apply congrArg (Dist.bind (PubEnc.indCpaPubOracle (elGamal inst.G) b).initialState)
  funext pk
  exact congrArg (Dist.map Prod.fst) (hstate D pk)

private theorem elGamalParamScheme_unsignedAdv_eq (inst : PrimeGroupInst)
    (D : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (Fin 2 → inst.G)) Bool) :
    letI := inst.grp.toFiniteCyclicGroup
    unsignedAdvantage (evalGroupOp inst.G) D
      (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).left
      (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).right =
    unsignedAdvantage (evalGroupOp inst.G) (pullBackPubLoRAdv pairToFin2 D)
      (IndCpaPub (elGamal inst.G)).left
      (IndCpaPub (elGamal inst.G)).right := by
  letI := inst.grp.toFiniteCyclicGroup
  unfold unsignedAdvantage signedAdvantage
  have hL := congrArg Dist.probBool (elGamalParamScheme_run_eq inst false D)
  have hR := congrArg Dist.probBool (elGamalParamScheme_run_eq inst true D)
  exact congrArg Rat.abs (congr (congrArg HSub.hSub hL) hR)

private theorem mapPubLoRCt_stepCost {OpI I₁ PK M C₁ C₂ : Type}
    {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {R : Type} [ResourceAlgebra R]
    {Md : CostModel OpI I₁ R} {f : C₁ → C₂} {c : R}
    {r : OracleReduction Op O₁ (PubLoRSpec PK M C₁)}
    (hr : ∀ q₂, ReductionCostLe Md c (r.queries q₂)) :
    ∀ q₂, ReductionCostLe Md c ((r.mapPubLoRCt f).queries q₂) := by
  intro q₂
  cases q₂ with
  | inl u => cases u; exact hr (.inl ())
  | inr p =>
    dsimp only [OracleReduction.mapPubLoRCt, Comp.map]
    refine ReductionCostLe.mono (ReductionCostLe.bind (hr (.inr p)) fun _ => ReductionCostLe.pure _) ?_
    rw [ResourceAlgebra.seq_zero_right]
    exact ResourceAlgebra.le_refl c

/-- Strictly parametric **zero-memory** (`stateType = Unit`, `peakMem = 0` words!) tight RSR
reduction for ElGamal `IND-CPA-Pub`: re-queries the stateless DDH challenge oracle on demand
instead of caching `(g^a, g^b, g^z)` in 3 words of local state!
Drops `initCost` from `⟨1, 1⟩ → ⟨0, 0⟩` and `peakMem` from `3 → 0` words while keeping identical
`stepCost = ⟨145, 267⟩`! -/
def ddhTightZeroMemParamRed (ctx : GroupHandle) (b : Bool) :
    OracleReduction (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) where
  stateType := Unit
  initialState := Comp.pure ()
  queries q :=
    match q with
    | .inl () =>
      (ReductionComp.query ()).bind fun st =>
      Comp.pure st.1
    | .inr p =>
      (ReductionComp.query ()).bind fun st =>
      (ReductionComp.sampleFin ctx.order ctx.orderPos).bind fun u =>
      (ReductionComp.sampleFin ctx.order ctx.orderPos).bind fun v =>
      (ReductionComp.groupPow st.2.1 u.val).bind fun p₁ =>
      (ReductionComp.groupPow ctx.gen v.val).bind fun p₂ =>
      (ReductionComp.groupMul p₁ p₂).bind fun c₁ =>
      (ReductionComp.groupPow st.2.2 u.val).bind fun p₃ =>
      (ReductionComp.groupPow st.1 v.val).bind fun p₄ =>
      (ReductionComp.groupMul p₃ p₄).bind fun prod =>
      let m := if b then p.2 else p.1
      (ReductionComp.groupMul m prod).bind fun c₂ =>
      Comp.pure (c₁, c₂)

/-- Strictly parametric zero-memory weight-2 tight RSR reduction family. -/
def ddhTightZeroMemParamFamily (ctx : GroupHandle) :
    ReductionFamily (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) :=
  ReductionFamily.append
    (ReductionFamily.single { red := ddhTightZeroMemParamRed ctx false, flip := false })
    (ReductionFamily.single { red := ddhTightZeroMemParamRed ctx true,  flip := true  })

/-- Standalone **zero-`Classical.choice`** zero-memory tight weight-2 DDH distinguisher. -/
def ddhTightZeroMemParamCombined (ctx : GroupHandle) :
    WinReduction (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (ctx.G × ctx.G)) Bool Bool :=
  (ddhTightZeroMemParamFamily ctx).combine (Nat.zero_lt_succ 1)

#audit_constructive ddhTightZeroMemParamCombined

/-- Exact observational equivalence between zero-memory and cached tight RSR on any DDH oracle
whose query simply returns its immutable triple `(g^a, g^b, g^z)`. -/
private theorem ddhTightZeroMemParamRed_obsEq_cached (inst : PrimeGroupInst) (b : Bool)
    (initDist : Dist (inst.G × inst.G × inst.G)) :
    letI := inst.grp.toFiniteCyclicGroup
    let o : OracleImpl (DDHSpec inst.G) :=
      { stateType := inst.G × inst.G × inst.G, initialState := initDist, queries := fun _ st => Dist.pure (st, st) }
    ObsEq
      ((ddhTightZeroMemParamRed inst.toHandle b).apply (evalGroupOp inst.G) o)
      ((ddhTightParamRed inst.toHandle b).apply (evalGroupOp inst.G) o) := by
  letI := inst.grp.toFiniteCyclicGroup
  intro o
  obs_eq_by_abstraction (fun st : Unit × (inst.G × inst.G × inst.G) => (st.2, st.2))
  refine ⟨?_, ?_⟩
  · simp only [OracleReduction.apply, ddhTightZeroMemParamRed, ddhTightParamRed,
      AdversaryComp.query, Comp.query, OracleReduction.evalAdversaryState,
      Dist.bind_assoc, Dist.pure_bind, Dist.map, o]
  · intro query ⟨u, t⟩
    cases u
    cases query with
    | inl u₀ =>
      cases u₀
      simp only [OracleReduction.apply, ddhTightZeroMemParamRed, ddhTightParamRed,
        ReductionComp.query, ReductionComp.get, Comp.query, Comp.bind,
        OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond, o]
    | inr p =>
      simp only [OracleReduction.apply, ddhTightZeroMemParamRed, ddhTightParamRed,
        ReductionComp.query, ReductionComp.get, ReductionComp.sampleFin, ReductionComp.groupPow,
        ReductionComp.groupMul, ReductionComp.op, Comp.query, Comp.bind,
        OracleReduction.evalReduction, Dist.pure_bind, Dist.map_bind, Dist.map_pure,
        mapSecond, o]

private theorem ddhTightZeroMemParam_unsignedAdvantage_eq (inst : PrimeGroupInst)
    (D : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (inst.G × inst.G)) Bool) :
    letI := inst.grp.toFiniteCyclicGroup
    unsignedAdvantage (evalGroupOp inst.G) ((ddhTightZeroMemParamCombined inst.toHandle).applyToAdversary D)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
    unsignedAdvantage (evalGroupOp inst.G) ((ddhTightParamCombined inst.toHandle).applyToAdversary D)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
  letI := inst.grp.toFiniteCyclicGroup
  have hbranch : ∀ b : Bool,
      signedAdvantage (evalGroupOp inst.G) ((ddhTightZeroMemParamRed inst.toHandle b).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      signedAdvantage (evalGroupOp inst.G) ((ddhTightParamRed inst.toHandle b).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    intro b
    rw [← signedAdvantage_reduction, ← signedAdvantage_reduction]
    unfold signedAdvantage
    have hR : Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((ddhTightZeroMemParamRed inst.toHandle b).apply (evalGroupOp inst.G) (ddhRealOracle inst.G))) =
        Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((ddhTightParamRed inst.toHandle b).apply (evalGroupOp inst.G) (ddhRealOracle inst.G))) :=
      obsEq_probBool_eq (ddhTightZeroMemParamRed_obsEq_cached inst b (ddhRealOracle inst.G).initialState)
        (evalGroupOp inst.G) D
    have hI : Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((ddhTightZeroMemParamRed inst.toHandle b).apply (evalGroupOp inst.G) (ddhIdealOracle inst.G))) =
        Dist.probBool (AdversaryComp.run (evalGroupOp inst.G) D
          ((ddhTightParamRed inst.toHandle b).apply (evalGroupOp inst.G) (ddhIdealOracle inst.G))) :=
      obsEq_probBool_eq (ddhTightZeroMemParamRed_obsEq_cached inst b (ddhIdealOracle inst.G).initialState)
        (evalGroupOp inst.G) D
    rw [hR, hI]
  have hL := signedAdvantage_reductionFamily_combine (evalGroupOp inst.G)
    (ddhTightZeroMemParamFamily inst.toHandle) (Nat.zero_lt_succ 1) D
    (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
  have hR := signedAdvantage_reductionFamily_combine (evalGroupOp inst.G)
    (ddhTightParamFamily inst.toHandle) (Nat.zero_lt_succ 1) D
    (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
  have hSum :
      sumRat ((List.finRange (ddhTightZeroMemParamFamily inst.toHandle).weight).map fun idx =>
        signedAdvantage (evalGroupOp inst.G) (((ddhTightZeroMemParamFamily inst.toHandle).select idx).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G)) =
      sumRat ((List.finRange (ddhTightParamFamily inst.toHandle).weight).map fun idx =>
        signedAdvantage (evalGroupOp inst.G) (((ddhTightParamFamily inst.toHandle).select idx).applyToAdversary D)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G)) := by
    dsimp only [ddhTightZeroMemParamFamily, ddhTightParamFamily, ReductionFamily.weight,
      ReductionFamily.select]
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      sumRat_cons, sumRat_nil, Fin.val_zero, Fin.val_succ, Nat.zero_lt_one,
      ↓reduceDIte, Nat.lt_irrefl, signedAdvantage_oriented_false, signedAdvantage_oriented_true]
    rw [hbranch false, hbranch true]
  have hW : (2 : Rat) * signedAdvantage (evalGroupOp inst.G) ((ddhTightZeroMemParamCombined inst.toHandle).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      (2 : Rat) * signedAdvantage (evalGroupOp inst.G) ((ddhTightParamCombined inst.toHandle).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
    dsimp only [ddhTightZeroMemParamCombined, ddhTightParamCombined]
    change ((ddhTightZeroMemParamFamily inst.toHandle).weight : Rat) * _ =
      ((ddhTightParamFamily inst.toHandle).weight : Rat) * _
    rw [hL, hR, hSum]
  unfold unsignedAdvantage
  have hs : signedAdvantage (evalGroupOp inst.G) ((ddhTightZeroMemParamCombined inst.toHandle).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
      signedAdvantage (evalGroupOp inst.G) ((ddhTightParamCombined inst.toHandle).applyToAdversary D)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by grind
  rw [hs]

private theorem ddhTightZeroMemParam_initCost_sound (ctx : GroupHandle) :
    ∀ idx : Fin (ddhTightZeroMemParamFamily ctx).weight,
      AdversaryCostLe (groupATCostModel ctx.G) ⟨0, 0⟩
        ((ddhTightZeroMemParamFamily ctx).select idx).red.initialState := by
  have h1 : ∀ b : Bool,
      AdversaryCostLe (groupATCostModel ctx.G) ⟨0, 0⟩ (ddhTightZeroMemParamRed ctx b).initialState :=
    fun _ => AdversaryCostLe.pure ()
  exact reductionFamily_append_initCost
    (reductionFamily_single_initCost (h1 false))
    (reductionFamily_single_initCost (h1 true))

private theorem ddhTightZeroMemParam_stepCost_sound (ctx : GroupHandle) :
    ∀ (idx : Fin (ddhTightZeroMemParamFamily ctx).weight) q₂,
      ReductionCostLe (groupATCostModel ctx.G) ⟨145, 267⟩
        (((ddhTightZeroMemParamFamily ctx).select idx).red.queries q₂) := by
  have h1 : ∀ (b : Bool) q₂,
      ReductionCostLe (groupATCostModel ctx.G) ⟨145, 267⟩ ((ddhTightZeroMemParamRed ctx b).queries q₂) := by
    intro b q₂
    cases q₂ with
    | inl u =>
      dsimp only [ddhTightZeroMemParamRed]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind (reductionCostLe_query ()) fun _ => ReductionCostLe.pure _) ?_
      dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
      exact ⟨by omega, by omega⟩
    | inr p =>
      dsimp only [ddhTightZeroMemParamRed, ReductionComp.groupPow, ReductionComp.groupMul]
      refine ReductionCostLe.mono
        (ReductionCostLe.bind (reductionCostLe_query ()) fun st =>
         ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun u =>
         ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun v =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow st.2.1 u.val)) fun p₁ =>
         ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow ctx.gen v.val)) fun p₂ =>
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

/-! ### 4C. Trusted `StateShape` Peak-Memory Certificates for All Three Reductions -/

/-- Helper: any `ReductionComp` with a uniform state-size bound preserves `Inv := fun _ => True`
at constant `peak` memory. -/
private theorem reductionStateSafe_of_noSet {OpI O_I S α : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    {mem : S → Nat} {peak : Nat} (hmem : ∀ s, mem s ≤ peak) :
    ∀ (c : ReductionComp Op O S α) (s : S), ReductionStateSafe mem (fun _ => True) peak c s := by
  intro c s
  induction c generalizing s with
  | pure a => exact .pure a trivial
  | call i k ih =>
    cases i with
    | oracle q => exact .oracle q k (fun r => ih r s)
    | rand rd  => exact .rand rd k (fun x => ih x s)
    | op p     => exact .op p k (fun y => ih y s)
    | getState => exact .getState k (ih s s)
    | setState s' => exact .setState s' k (hmem s') (ih () s')

/-- Helper: any `AdversaryComp` trivially satisfies `AdversaryOutputPred (fun _ => True)`. -/
private theorem adversaryOutputPred_true {OpI O_I α : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} :
    ∀ (c : AdversaryComp Op O α), AdversaryOutputPred (fun _ => True) c := by
  intro c
  induction c with
  | pure a => exact .pure trivial
  | call i k ih => exact .call i k ih

/-- Constant-footprint `PeakStateLe` certificate whenever `∀ s, mem s ≤ peak`. -/
private def peakStateLe_of_constBound {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (mem : r.stateType → Nat) (peak : Nat)
    (hmem : ∀ s, mem s ≤ peak) :
    r.PeakStateLe mem peak where
  Inv _         := True
  inv_mem s _   := hmem s
  init_inv      := adversaryOutputPred_true r.initialState
  step_safe q s _ := reductionStateSafe_of_noSet hmem (r.queries q) s

/-- Strictly parametric Hybrid weight-`2q` reduction family targeting `Fin 2 → ctx.G` ciphertexts. -/
def ddhHybridSchemeFamily (ctx : GroupHandle) (q : Nat) :
    ReductionFamily (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (Fin 2 → ctx.G)) :=
  ReductionFamily.family q fun i =>
    ReductionFamily.append
      (ReductionFamily.single { red := (ddhHybridParamStepRed ctx q i false).mapPubLoRCt pairToFin2, flip := false })
      (ReductionFamily.single { red := (ddhHybridParamStepRed ctx q i true).mapPubLoRCt pairToFin2,  flip := true  })

/-- Strictly parametric cached Tight RSR weight-`2` reduction family targeting `Fin 2 → ctx.G` ciphertexts. -/
def ddhTightCachedSchemeFamily (ctx : GroupHandle) :
    ReductionFamily (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (Fin 2 → ctx.G)) :=
  ReductionFamily.append
    (ReductionFamily.single { red := (ddhTightParamRed ctx false).mapPubLoRCt pairToFin2, flip := false })
    (ReductionFamily.single { red := (ddhTightParamRed ctx true).mapPubLoRCt pairToFin2,  flip := true  })

/-- Strictly parametric zero-memory Tight RSR weight-`2` reduction family targeting `Fin 2 → ctx.G` ciphertexts. -/
def ddhTightZeroMemSchemeFamily (ctx : GroupHandle) :
    ReductionFamily (GroupOpSpec ctx.G) (DDHSpec ctx.G) (PubLoRSpec ctx.G ctx.G (Fin 2 → ctx.G)) :=
  ReductionFamily.append
    (ReductionFamily.single { red := (ddhTightZeroMemParamRed ctx false).mapPubLoRCt pairToFin2, flip := false })
    (ReductionFamily.single { red := (ddhTightZeroMemParamRed ctx true).mapPubLoRCt pairToFin2,  flip := true  })

#audit_constructive elGamalParamScheme
#audit_constructive ddhHybridSchemeFamily
#audit_constructive ddhTightCachedSchemeFamily
#audit_constructive ddhTightZeroMemSchemeFamily

private theorem ddhHybridSchemeFamily_weight (ctx : GroupHandle) (q : Nat) :
    (ddhHybridSchemeFamily ctx q).weight = 2 * q := by
  have hsum : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => 2) = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp only [ReductionFamily.sumFinNat, ih]; omega
  exact hsum q

/-- Helper: every branch of `ddhHybridSchemeFamily ctx q` has `stateType = Nat`. -/
private theorem ddhHybridSchemeFamily_stateType (ctx : GroupHandle) (q : Nat)
    (idx : Fin (ddhHybridSchemeFamily ctx q).weight) :
    ((ddhHybridSchemeFamily ctx q).select idx).red.stateType = Nat := by
  dsimp only [ddhHybridSchemeFamily, ReductionFamily.select]
  split <;> rfl

/-- Helper: every branch of `ddhTightCachedSchemeFamily ctx` has `stateType = (ctx.G × ctx.G × ctx.G)`. -/
private theorem ddhTightCachedSchemeFamily_stateType (ctx : GroupHandle)
    (idx : Fin (ddhTightCachedSchemeFamily ctx).weight) :
    ((ddhTightCachedSchemeFamily ctx).select idx).red.stateType = (ctx.G × ctx.G × ctx.G) := by
  dsimp only [ddhTightCachedSchemeFamily, ReductionFamily.select]
  split <;> rfl

/-- Helper: every branch of `ddhTightZeroMemSchemeFamily ctx` has `stateType = Unit`. -/
private theorem ddhTightZeroMemSchemeFamily_stateType (ctx : GroupHandle)
    (idx : Fin (ddhTightZeroMemSchemeFamily ctx).weight) :
    ((ddhTightZeroMemSchemeFamily ctx).select idx).red.stateType = Unit := by
  dsimp only [ddhTightZeroMemSchemeFamily, ReductionFamily.select]
  split <;> rfl

/-- **Verified Scheme Submission 1**: `ElGamal + Hybrid (2q)` (`schemeOpCost = ⟨70, 132⟩`,
type-enforced `ctLen = 2`, `weight = 2q`, `δ = 0`, `stepCost = ⟨73, 135⟩`, trusted `StateShape.nat`
`peakMem = 1` word). -/
def elGamalHybridSchemeSubmission (q : Nat) (hq : 0 < q) :
    ParametricSchemeSubmission (ddhPubEncSchemeChallenge q) where
  name             := "ElGamal + Hybrid (2q)"
  scheme           := elGamalParamScheme
  correct          := elGamalParamScheme_correct
  schemeOpCost     := ⟨70, 132⟩
  schemeCost_sound := elGamalParamScheme_cost_sound
  bandwidth        := 2
  bandwidth_eq _   := rfl
  family ctx       := ddhHybridSchemeFamily ctx q
  weight           := 2 * q
  weightPos        := Nat.mul_pos (Nat.zero_lt_succ 1) hq
  weight_eq ctx    := ddhHybridSchemeFamily_weight ctx q
  statLoss _       := 0
  statLossNonneg _ := by grind
  soundness inst D hD := by
    dsimp only [ddhPubEncSchemeChallenge] at inst D hD ⊢
    letI := inst.grp.toFiniteCyclicGroup
    let D2 : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (Fin 2 → inst.G)) Bool := D
    have hpull := (elGamalHybridParamSubmission q hq).soundness inst
      (pullBackPubLoRAdv pairToFin2 D2) (pullBackPubLoRAdv_queryLe pairToFin2 hD)
    dsimp only [elGamalParamChallenge, DecisionalDH] at hpull ⊢
    have hadv := elGamalParamScheme_unsignedAdv_eq inst D2
    have hwa : reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
          (ddhHybridSchemeFamily inst.toHandle q) D2 (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
        reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
          (ddhHybridParamFamily inst.toHandle q) (pullBackPubLoRAdv pairToFin2 D2)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
      simp only [ddhHybridSchemeFamily, ddhHybridParamFamily, reductionFamilyWeightedAdvantage_family]
      apply sumRat_congr
      intro i _
      simp only [reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_single,
        signedAdvantage_oriented_false, signedAdvantage_oriented_true, mapPubLoRCt_applyToAdversary]
    have hpos1 : 0 < (ddhHybridSchemeFamily inst.toHandle q).weight := by
      rw [ddhHybridSchemeFamily_weight]; exact Nat.mul_pos (Nat.zero_lt_succ 1) hq
    have hpos2 : 0 < (ddhHybridParamFamily inst.toHandle q).weight := by
      rw [ddhHybridParamFamily_weight]; exact Nat.mul_pos (Nat.zero_lt_succ 1) hq
    have hL := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
      (ddhHybridSchemeFamily inst.toHandle q) hpos1 D2 (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    have hR := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
      (ddhHybridParamFamily inst.toHandle q) hpos2 (pullBackPubLoRAdv pairToFin2 D2)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    have hEq : unsignedAdvantage (evalGroupOp inst.G)
          (((ddhHybridSchemeFamily inst.toHandle q).combine hpos1).applyToAdversary D2)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
        unsignedAdvantage (evalGroupOp inst.G)
          (((ddhHybridParamFamily inst.toHandle q).combine hpos2).applyToAdversary
            (pullBackPubLoRAdv pairToFin2 D2))
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
      have hmul : ((ddhHybridSchemeFamily inst.toHandle q).weight : Rat) *
            unsignedAdvantage (evalGroupOp inst.G)
              (((ddhHybridSchemeFamily inst.toHandle q).combine hpos1).applyToAdversary D2)
              (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
          ((ddhHybridParamFamily inst.toHandle q).weight : Rat) *
            unsignedAdvantage (evalGroupOp inst.G)
              (((ddhHybridParamFamily inst.toHandle q).combine hpos2).applyToAdversary
                (pullBackPubLoRAdv pairToFin2 D2))
              (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
        rw [← hL, ← hR, hwa]
      rw [ddhHybridSchemeFamily_weight, ddhHybridParamFamily_weight] at hmul
      have hne : ((2 * q : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.mul_pos (Nat.zero_lt_succ 1) hq)
      grind
    change unsignedAdvantage (evalGroupOp inst.G) D2
        (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).left
        (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).right ≤
      ((2 * q : Nat) : Rat) * unsignedAdvantage (evalGroupOp inst.G)
        (((ddhHybridSchemeFamily inst.toHandle q).combine hpos1).applyToAdversary D2)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) + 0
    rw [hadv, hEq]
    exact hpull
  initCost         := ⟨0, 0⟩
  stepCost         := ⟨73, 135⟩
  initCost_sound ctx := by
    refine reductionFamily_family_initCost (fun i => ?_)
    exact reductionFamily_append_initCost
      (reductionFamily_single_initCost (AdversaryCostLe.pure (0 : Nat)))
      (reductionFamily_single_initCost (AdversaryCostLe.pure (0 : Nat)))
  stepCost_sound ctx := by
    refine reductionFamily_family_stepCost (fun i => ?_)
    have hstep : ∀ b q₂, ReductionCostLe (groupATCostModel ctx.G) ⟨73, 135⟩
        ((ddhHybridParamStepRed ctx q i b).queries q₂) := fun b q₂ => by
      cases q₂ with
      | inl u =>
        dsimp only [ddhHybridParamStepRed]
        refine ReductionCostLe.mono
          (ReductionCostLe.bind (reductionCostLe_query ()) fun _ => ReductionCostLe.pure _) ?_
        dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
        exact ⟨by omega, by omega⟩
      | inr p =>
        dsimp only [ddhHybridParamStepRed, ReductionComp.groupPow, ReductionComp.groupMul]
        refine ReductionCostLe.mono
          (ReductionCostLe.bind reductionCostLe_get fun cnt =>
           ReductionCostLe.bind (reductionCostLe_set (cnt + 1)) fun _ =>
           ReductionCostLe.bind (reductionCostLe_query ()) fun t =>
           (by
             by_cases hlt : cnt < i.val
             · simp only [hlt, ↓reduceIte]
               refine ReductionCostLe.mono
                 (ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun r =>
                  ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow ctx.gen r.val)) fun c₁ =>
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
                   (ReductionCostLe.bind (reductionCostLe_sampleFin ctx.order ctx.orderPos) fun r =>
                    ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow ctx.gen r.val)) fun c₁ =>
                    ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.pow t.1 r.val)) fun shared =>
                    ReductionCostLe.bind (reductionCostLe_op (GroupOpIdx.mul p.1 shared)) fun c₂ =>
                    ReductionCostLe.pure (c₁, c₂)) ?_
                 dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
                 exact ⟨by omega, by omega⟩
             : ReductionCostLe (groupATCostModel ctx.G) ⟨70, 132⟩ _)) ?_
        dsimp only [ResourceAlgebra.le, ResourceAlgebra.seq, ResourceAlgebra.zero, groupATCostModel]
        exact ⟨by omega, by omega⟩
    exact reductionFamily_append_stepCost
      (reductionFamily_single_stepCost (mapPubLoRCt_stepCost (hstep false)))
      (reductionFamily_single_stepCost (mapPubLoRCt_stepCost (hstep true)))
  stateShape _ _   := .nat
  stateType_eq ctx := ddhHybridSchemeFamily_stateType ctx q
  peakMem          := 1
  peakMem_sound ctx idx :=
    ⟨fun _ => 1, Nat.le_refl 1,
      ⟨(peakStateLe_of_constBound ((ddhHybridSchemeFamily ctx q).select idx).red
        _ 1 (fun _ => Nat.le_refl 1)).toBounded⟩⟩

/-- **Verified Scheme Submission 2**: `ElGamal + Tight RSR (cached)` (`schemeOpCost = ⟨70, 132⟩`,
type-enforced `ctLen = 2`, `weight = 2`, `δ = 1/|G|`, `initCost = ⟨1, 1⟩`, `stepCost = ⟨145, 267⟩`,
trusted `StateShape` `(elem × elem × elem)` `peakMem = 3` words). -/
def elGamalTightCachedSchemeSubmission (q : Nat) :
    ParametricSchemeSubmission (ddhPubEncSchemeChallenge q) where
  name             := "ElGamal + Tight RSR (cached)"
  scheme           := elGamalParamScheme
  correct          := elGamalParamScheme_correct
  schemeOpCost     := ⟨70, 132⟩
  schemeCost_sound := elGamalParamScheme_cost_sound
  bandwidth        := 2
  bandwidth_eq _   := rfl
  family ctx       := ddhTightCachedSchemeFamily ctx
  weight           := 2
  weightPos        := Nat.zero_lt_succ 1
  weight_eq _      := rfl
  statLoss inst    := (1 : Rat) / (inst.grp.order : Rat)
  statLossNonneg inst := rat_div_nonneg (by grind) (rat_natCast_nonneg inst.grp.order)
  soundness inst D hD := by
    dsimp only [ddhPubEncSchemeChallenge] at inst D hD ⊢
    letI := inst.grp.toFiniteCyclicGroup
    let D2 : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (Fin 2 → inst.G)) Bool := D
    have hpull := (elGamalTightParamSubmission q).soundness inst
      (pullBackPubLoRAdv pairToFin2 D2) (pullBackPubLoRAdv_queryLe pairToFin2 hD)
    dsimp only [elGamalParamChallenge, DecisionalDH] at hpull ⊢
    have hadv := elGamalParamScheme_unsignedAdv_eq inst D2
    have hwa : reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
          (ddhTightCachedSchemeFamily inst.toHandle) D2 (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
        reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
          (ddhTightParamFamily inst.toHandle) (pullBackPubLoRAdv pairToFin2 D2)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
      simp only [ddhTightCachedSchemeFamily, ddhTightParamFamily,
        reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_single,
        signedAdvantage_oriented_false, signedAdvantage_oriented_true, mapPubLoRCt_applyToAdversary]
    have hL := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
      (ddhTightCachedSchemeFamily inst.toHandle) (Nat.zero_lt_succ 1) D2
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    have hR := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
      (ddhTightParamFamily inst.toHandle) (Nat.zero_lt_succ 1) (pullBackPubLoRAdv pairToFin2 D2)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    have hEq : unsignedAdvantage (evalGroupOp inst.G)
          (((ddhTightCachedSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
        unsignedAdvantage (evalGroupOp inst.G)
          (((ddhTightParamFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary
            (pullBackPubLoRAdv pairToFin2 D2))
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
      have hmul : (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
            (((ddhTightCachedSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
          (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
            (((ddhTightParamFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary
              (pullBackPubLoRAdv pairToFin2 D2))
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
        change ((ddhTightCachedSchemeFamily inst.toHandle).weight : Rat) * _ =
          ((ddhTightParamFamily inst.toHandle).weight : Rat) * _
        rw [← hL, ← hR, hwa]
      grind
    change unsignedAdvantage (evalGroupOp inst.G) D2
        (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).left
        (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).right ≤
      (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
        (((ddhTightCachedSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) +
      (1 : Rat) / (inst.grp.order : Rat)
    rw [hadv, hEq]
    exact hpull
  initCost         := ⟨1, 1⟩
  stepCost         := ⟨145, 267⟩
  initCost_sound ctx :=
    reductionFamily_append_initCost
      (reductionFamily_single_initCost (ddhTightParam_initCost_sound ctx ⟨0, Nat.zero_lt_succ 1⟩))
      (reductionFamily_single_initCost (ddhTightParam_initCost_sound ctx ⟨1, Nat.lt_succ_self 1⟩))
  stepCost_sound ctx :=
    reductionFamily_append_stepCost
      (reductionFamily_single_stepCost (mapPubLoRCt_stepCost (ddhTightParam_stepCost_sound ctx ⟨0, Nat.zero_lt_succ 1⟩)))
      (reductionFamily_single_stepCost (mapPubLoRCt_stepCost (ddhTightParam_stepCost_sound ctx ⟨1, Nat.lt_succ_self 1⟩)))
  stateShape _ _   := .pair (.atom ()) (.pair (.atom ()) (.atom ()))
  stateType_eq ctx := ddhTightCachedSchemeFamily_stateType ctx
  peakMem          := 3
  peakMem_sound ctx idx :=
    ⟨fun _ => 3, Nat.le_refl 3,
      ⟨(peakStateLe_of_constBound ((ddhTightCachedSchemeFamily ctx).select idx).red
        _ 3 (fun _ => Nat.le_refl 3)).toBounded⟩⟩

/-- **Verified Scheme Submission 3**: `ElGamal + Tight RSR (0-mem)` (`schemeOpCost = ⟨70, 132⟩`,
type-enforced `ctLen = 2`, `weight = 2`, `δ = 1/|G|`, `initCost = ⟨0, 0⟩`, `stepCost = ⟨145, 267⟩`,
trusted `StateShape.unit` `peakMem = 0` words!). Strictly Pareto-dominates `ElGamal + Tight RSR (cached)`! -/
def elGamalTightZeroMemSchemeSubmission (q : Nat) :
    ParametricSchemeSubmission (ddhPubEncSchemeChallenge q) where
  name             := "ElGamal + Tight RSR (0-mem)"
  scheme           := elGamalParamScheme
  correct          := elGamalParamScheme_correct
  schemeOpCost     := ⟨70, 132⟩
  schemeCost_sound := elGamalParamScheme_cost_sound
  bandwidth        := 2
  bandwidth_eq _   := rfl
  family ctx       := ddhTightZeroMemSchemeFamily ctx
  weight           := 2
  weightPos        := Nat.zero_lt_succ 1
  weight_eq _      := rfl
  statLoss inst    := (1 : Rat) / (inst.grp.order : Rat)
  statLossNonneg inst := rat_div_nonneg (by grind) (rat_natCast_nonneg inst.grp.order)
  soundness inst D hD := by
    dsimp only [ddhPubEncSchemeChallenge] at inst D hD ⊢
    letI := inst.grp.toFiniteCyclicGroup
    let D2 : AdversaryComp (GroupOpSpec inst.G) (PubLoRSpec inst.G inst.G (Fin 2 → inst.G)) Bool := D
    have hcached := (elGamalTightParamSubmission q).soundness inst
      (pullBackPubLoRAdv pairToFin2 D2) (pullBackPubLoRAdv_queryLe pairToFin2 hD)
    have heq0 := ddhTightZeroMemParam_unsignedAdvantage_eq inst (pullBackPubLoRAdv pairToFin2 D2)
    dsimp only [elGamalParamChallenge, DecisionalDH] at hcached ⊢
    have hadv := elGamalParamScheme_unsignedAdv_eq inst D2
    have hwa : reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
          (ddhTightZeroMemSchemeFamily inst.toHandle) D2 (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
        reductionFamilyWeightedAdvantage (evalGroupOp inst.G)
          (ddhTightZeroMemParamFamily inst.toHandle) (pullBackPubLoRAdv pairToFin2 D2)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
      simp only [ddhTightZeroMemSchemeFamily, ddhTightZeroMemParamFamily,
        reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_single,
        signedAdvantage_oriented_false, signedAdvantage_oriented_true, mapPubLoRCt_applyToAdversary]
    have hL := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
      (ddhTightZeroMemSchemeFamily inst.toHandle) (Nat.zero_lt_succ 1) D2
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    have hR := reductionFamilyWeightedAdvantage_abs_combine (evalGroupOp inst.G)
      (ddhTightZeroMemParamFamily inst.toHandle) (Nat.zero_lt_succ 1) (pullBackPubLoRAdv pairToFin2 D2)
      (ddhRealOracle inst.G) (ddhIdealOracle inst.G)
    have hEq : unsignedAdvantage (evalGroupOp inst.G)
          (((ddhTightZeroMemSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
        unsignedAdvantage (evalGroupOp inst.G)
          (((ddhTightParamFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary
            (pullBackPubLoRAdv pairToFin2 D2))
          (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
      have hmul : (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
            (((ddhTightZeroMemSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
          (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
            (((ddhTightZeroMemParamFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary
              (pullBackPubLoRAdv pairToFin2 D2))
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
        change ((ddhTightZeroMemSchemeFamily inst.toHandle).weight : Rat) * _ =
          ((ddhTightZeroMemParamFamily inst.toHandle).weight : Rat) * _
        rw [← hL, ← hR, hwa]
      have hstep1 : unsignedAdvantage (evalGroupOp inst.G)
            (((ddhTightZeroMemSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) =
          unsignedAdvantage (evalGroupOp inst.G)
            ((ddhTightZeroMemParamCombined inst.toHandle).applyToAdversary (pullBackPubLoRAdv pairToFin2 D2))
            (ddhRealOracle inst.G) (ddhIdealOracle inst.G) := by
        dsimp only [ddhTightZeroMemParamCombined]
        grind
      exact hstep1.trans heq0
    change unsignedAdvantage (evalGroupOp inst.G) D2
        (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).left
        (IndCpaPub ((elGamalParamScheme inst.toHandle).toPubEnc inst)).right ≤
      (2 : Rat) * unsignedAdvantage (evalGroupOp inst.G)
        (((ddhTightZeroMemSchemeFamily inst.toHandle).combine (Nat.zero_lt_succ 1)).applyToAdversary D2)
        (ddhRealOracle inst.G) (ddhIdealOracle inst.G) +
      (1 : Rat) / (inst.grp.order : Rat)
    rw [hadv, hEq]
    exact hcached
  initCost         := ⟨0, 0⟩
  stepCost         := ⟨145, 267⟩
  initCost_sound ctx :=
    reductionFamily_append_initCost
      (reductionFamily_single_initCost (ddhTightZeroMemParam_initCost_sound ctx ⟨0, Nat.zero_lt_succ 1⟩))
      (reductionFamily_single_initCost (ddhTightZeroMemParam_initCost_sound ctx ⟨1, Nat.lt_succ_self 1⟩))
  stepCost_sound ctx :=
    reductionFamily_append_stepCost
      (reductionFamily_single_stepCost (mapPubLoRCt_stepCost (ddhTightZeroMemParam_stepCost_sound ctx ⟨0, Nat.zero_lt_succ 1⟩)))
      (reductionFamily_single_stepCost (mapPubLoRCt_stepCost (ddhTightZeroMemParam_stepCost_sound ctx ⟨1, Nat.lt_succ_self 1⟩)))
  stateShape _ _   := .unit
  stateType_eq ctx := ddhTightZeroMemSchemeFamily_stateType ctx
  peakMem          := 0
  peakMem_sound ctx idx :=
    ⟨fun _ => 0, Nat.le_refl 0,
      ⟨(peakStateLe_of_constBound ((ddhTightZeroMemSchemeFamily ctx).select idx).red
        _ 0 (fun _ => Nat.le_refl 0)).toBounded⟩⟩

/-- **Leaderboard Theorem 3 (Machine-Checked Strict Memory Dominance + 2-Point Pareto Frontier)**:
for EVERY concrete `inst : PrimeGroupInst` and EVERY `q ≥ 2`, on the 3-submission
`ddhPubEncSchemeChallenge q` leaderboard:
1. `ElGamal + Tight RSR (0-mem)` **strictly Pareto-dominates** `ElGamal + Tight RSR (cached)`
   (saving 3 words of persistent state memory and `⟨25, 1⟩` memory-aware `AT` overhead!),
2. `ElGamal + Hybrid (2q)` and `ElGamal + Tight RSR (0-mem)` are mutually non-dominating,
3. The 6-axis Pareto frontier is **exactly** `{ElGamal + Hybrid (2q), ElGamal + Tight RSR (0-mem)}`,
   with `ElGamal + Tight RSR (cached)` eliminated! -/
theorem ddhSchemeLeaderboard_pareto_and_dominance (inst : PrimeGroupInst) (q : Nat) (hq : 2 ≤ q) :
    let mHybrid  := (elGamalHybridSchemeSubmission q (by omega)).metrics inst
    let mCached  := (elGamalTightCachedSchemeSubmission q).metrics inst
    let mZeroMem := (elGamalTightZeroMemSchemeSubmission q).metrics inst
    let board    := [mHybrid, mCached, mZeroMem]
    mZeroMem.dominates mCached = true ∧
    mHybrid.dominates mZeroMem = false ∧
    mZeroMem.dominates mHybrid = false ∧
    mHybrid.isParetoOptimal board = true ∧
    mCached.isParetoOptimal board = false ∧
    mZeroMem.isParetoOptimal board = true := by
  intro mHybrid mCached mZeroMem board
  have hStPos : (0 : Rat) < (1 : Rat) / (inst.grp.order : Rat) := by
    have hordPos : (0 : Rat) < (inst.grp.order : Rat) := by
      have hne := rat_natCast_ne_zero inst.grp.order_pos
      have hnn := rat_natCast_nonneg inst.grp.order
      grind
    rw [Rat.div_def]
    have hinv : (0 : Rat) < ((inst.grp.order : Rat))⁻¹ := by
      have hnn := rat_inv_nonneg (Rat.le_of_lt hordPos)
      have hne0 : ((inst.grp.order : Rat))⁻¹ ≠ 0 := by
        intro hz
        have h1 : (inst.grp.order : Rat) * ((inst.grp.order : Rat))⁻¹ = 1 :=
          Rat.mul_inv_cancel _ (by grind)
        rw [hz] at h1; grind
      grind
    exact Rat.mul_pos (by grind) hinv
  have hDomZC : mZeroMem.dominates mCached = true := by
    unfold SchemeSubmissionMetrics.dominates
    dsimp only [mZeroMem, mCached, ParametricSchemeSubmission.metrics,
      elGamalTightZeroMemSchemeSubmission, elGamalTightCachedSchemeSubmission,
      ddhPubEncSchemeChallenge, ATCost.withMemory]
    simp; omega
  have hNotHZ : mHybrid.dominates mZeroMem = false := by
    unfold SchemeSubmissionMetrics.dominates
    dsimp only [mHybrid, mZeroMem, ParametricSchemeSubmission.metrics,
      elGamalHybridSchemeSubmission, elGamalTightZeroMemSchemeSubmission]
    have hnw : ¬ (2 * q ≤ 2) := by omega
    simp [hnw]
  have hNotHC : mHybrid.dominates mCached = false := by
    unfold SchemeSubmissionMetrics.dominates
    dsimp only [mHybrid, mCached, ParametricSchemeSubmission.metrics,
      elGamalHybridSchemeSubmission, elGamalTightCachedSchemeSubmission]
    have hnw : ¬ (2 * q ≤ 2) := by omega
    simp [hnw]
  have hNotZH : mZeroMem.dominates mHybrid = false := by
    unfold SchemeSubmissionMetrics.dominates
    dsimp only [mZeroMem, mHybrid, ParametricSchemeSubmission.metrics,
      elGamalTightZeroMemSchemeSubmission, elGamalHybridSchemeSubmission]
    have hns : ¬ ((1 : Rat) / (inst.grp.order : Rat) ≤ 0) := by grind
    simp [hns]
  have hNotCH : mCached.dominates mHybrid = false := by
    unfold SchemeSubmissionMetrics.dominates
    dsimp only [mCached, mHybrid, ParametricSchemeSubmission.metrics,
      elGamalTightCachedSchemeSubmission, elGamalHybridSchemeSubmission]
    have hns : ¬ ((1 : Rat) / (inst.grp.order : Rat) ≤ 0) := by grind
    simp [hns]
  have hNotCZ : mCached.dominates mZeroMem = false := by
    unfold SchemeSubmissionMetrics.dominates
    dsimp only [mCached, mZeroMem, ParametricSchemeSubmission.metrics,
      elGamalTightCachedSchemeSubmission, elGamalTightZeroMemSchemeSubmission]
    have hnm : ¬ (3 ≤ 0) := by omega
    simp [hnm]
  have hRefl : ∀ m : SchemeSubmissionMetrics, m.dominates m = false := fun m => by
    unfold SchemeSubmissionMetrics.dominates
    simp [Nat.lt_irrefl, Rat.lt_irrefl]
  refine ⟨hDomZC, hNotHZ, hNotZH, ?_, ?_, ?_⟩
  · simp [SchemeSubmissionMetrics.isParetoOptimal, board, hRefl, hNotCH, hNotZH]
  · simp [SchemeSubmissionMetrics.isParetoOptimal, board, hDomZC]
  · simp [SchemeSubmissionMetrics.isParetoOptimal, board, hRefl, hNotHZ, hNotCZ]

end ConstructiveReductions
