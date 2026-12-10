import ConstructiveReductions.Calculus.Soundness
import Lean

/-!
# Game-Hopping Tactics & Constructivity Auditor (`Tactic.GameHopping`)

Provides Hopscotch-parity proof automation plus constructive verification commands:
- `obs_eq`, `obs_eq_bounded`: turn `IndProof` into `ObsEq` / `ObsEqBounded`
- `by_abstraction f`, `by_abstraction ← f`: discharge `IndProof` via `CorrectAbstraction`
- `by_rand_abstraction f`, `by_rand_abstraction ← f`: discharge `IndProof` via `CorrectAbstractionBind`
- `obs_eq_by_abstraction`, `obs_eq_by_rand_abstraction` (forward & `←`)
- `game_hopping_reduce_assumption`: automatically discharge `r ◇ o₁ ≈ r ◇ o₂` (or `o₁ ≈ o₂`)
  against any available assumption in `IndAs` (forward or `symm`, across `Unit`, `Bool`, `Sum`, `Prod`)
- `game_hopping_basic [G₀, ..., Gₙ]` and `game_hopping [G₀, ..., Gₙ]`: multi-hop chaining
- `game_hopping_until_bad ℓ r_ext`: apply constructive Identical-Until-Bad to `WinAs ℓ`
- `#audit_constructive decl`: verify via `Lean.collectAxioms` that `decl` uses ZERO
  `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler`!
-/

namespace ConstructiveReductions

/-- Every `OracleReduction` trivially satisfies `QueryBound r q_out .top`. -/
theorem OracleReduction.QueryBound.top {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q_out : ENat) :
    r.QueryBound q_out .top :=
  fun A _ => Comp.QueryLe.top AdversaryEffect.isOracle (r.applyToAdversary A)

/-- Convenience wrapper for `IndProof.reduction` when the inner assumption is unbounded (`.top`). -/
def IndProof.reductionTop {OpI IIdx WIdx I₁ I₂ : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) {o₁ o₂ : OracleImpl O₁} (q_out : ENat)
    (π : IndProof evalOp IndAs WinAs .top o₁ o₂) :
    IndProof evalOp IndAs WinAs q_out (r.apply evalOp o₁) (r.apply evalOp o₂) :=
  .reduction r q_out .top (OracleReduction.QueryBound.top r q_out) π

end ConstructiveReductions

open Lean Elab Tactic Meta Command
open ConstructiveReductions

/-- Turn an `IndProof` goal into an exact `ObsEq` goal. -/
syntax "obs_eq" : tactic

macro_rules
  | `(tactic| obs_eq) => `(tactic| refine IndProof.ofObsEq ?_)

/-- Turn an `IndProof` goal into a query-bounded `ObsEqBounded` goal. -/
syntax "obs_eq_bounded" : tactic

macro_rules
  | `(tactic| obs_eq_bounded) => `(tactic| refine IndProof.ofObsEqBounded ?_)

/-- Discharge an `ObsEq` or `IndProof` goal using a deterministic or randomized abstraction map. -/
syntax (name := byAbstractionForward) "by_abstraction" term : tactic
syntax (name := byAbstractionSymm) "by_abstraction" "←" term : tactic
syntax (name := byRandAbstractionForward) "by_rand_abstraction" term : tactic
syntax (name := byRandAbstractionSymm) "by_rand_abstraction" "←" term : tactic
syntax (name := obsEqByAbstractionForward) "obs_eq_by_abstraction" term : tactic
syntax (name := obsEqByAbstractionSymm) "obs_eq_by_abstraction" "←" term : tactic
syntax (name := obsEqByRandAbstractionForward) "obs_eq_by_rand_abstraction" term : tactic
syntax (name := obsEqByRandAbstractionSymm) "obs_eq_by_rand_abstraction" "←" term : tactic

macro_rules (kind := byAbstractionForward)
  | `(tactic| by_abstraction $f:term) =>
      `(tactic| (refine IndProof.ofObsEq (obsEq_of_correctAbstraction _ _ $f ?_)))

macro_rules (kind := byAbstractionSymm)
  | `(tactic| by_abstraction ← $f:term) =>
      `(tactic| (refine IndProof.ofObsEq (ObsClose.symm (obsEq_of_correctAbstraction _ _ $f ?_))))

macro_rules (kind := byRandAbstractionForward)
  | `(tactic| by_rand_abstraction $f:term) =>
      `(tactic| (refine IndProof.ofObsEq (obsEq_of_correctAbstractionBind _ _ $f ?_)))

macro_rules (kind := byRandAbstractionSymm)
  | `(tactic| by_rand_abstraction ← $f:term) =>
      `(tactic| (refine IndProof.ofObsEq (ObsClose.symm (obsEq_of_correctAbstractionBind _ _ $f ?_))))

macro_rules (kind := obsEqByAbstractionForward)
  | `(tactic| obs_eq_by_abstraction $f:term) =>
      `(tactic| (refine obsEq_of_correctAbstraction _ _ $f ?_))

macro_rules (kind := obsEqByAbstractionSymm)
  | `(tactic| obs_eq_by_abstraction ← $f:term) =>
      `(tactic| (refine ObsClose.symm (obsEq_of_correctAbstraction _ _ $f ?_)))

macro_rules (kind := obsEqByRandAbstractionForward)
  | `(tactic| obs_eq_by_rand_abstraction $f:term) =>
      `(tactic| (refine obsEq_of_correctAbstractionBind _ _ $f ?_))

macro_rules (kind := obsEqByRandAbstractionSymm)
  | `(tactic| obs_eq_by_rand_abstraction ← $f:term) =>
      `(tactic| (refine ObsClose.symm (obsEq_of_correctAbstractionBind _ _ $f ?_)))

/-- Apply constructive Identical-Until-Bad against winning-game assumption `ℓ` using extractor `r_ext`. -/
syntax "game_hopping_until_bad" term:arg term:arg : tactic

macro_rules
  | `(tactic| game_hopping_until_bad $ℓ $r_ext) =>
      `(tactic| refine IndProof.untilBad $ℓ _ $r_ext ?_)

private partial def ccIndexCandidates (idxType : Expr) : TermElabM (Array Expr) := do
  let idxTypeWhnf ← withTransparency .all <| whnf idxType
  match idxTypeWhnf.getAppFnArgs with
  | (``Unit, #[]) =>
      pure #[mkConst ``Unit.unit]
  | (``PUnit, #[]) =>
      pure #[mkConst ``PUnit.unit idxTypeWhnf.getAppFn.constLevels!]
  | (``Empty, #[]) =>
      pure #[]
  | (``PEmpty, #[]) =>
      pure #[]
  | (``Bool, #[]) =>
      pure #[mkConst ``Bool.false, mkConst ``Bool.true]
  | (``Sum, #[α, β]) =>
      let lefts ← ccIndexCandidates α
      let rights ← ccIndexCandidates β
      let lefts ← lefts.mapM fun i => mkAppOptM ``Sum.inl #[some α, some β, some i]
      let rights ← rights.mapM fun i => mkAppOptM ``Sum.inr #[some α, some β, some i]
      pure (lefts ++ rights)
  | (``Prod, #[α, β]) =>
      let lefts ← ccIndexCandidates α
      let rights ← ccIndexCandidates β
      let mut candidates := #[]
      for i in lefts do
        for j in rights do
          candidates := candidates.push (← mkAppOptM ``Prod.mk #[some α, some β, some i, some j])
      pure candidates
  | _ =>
      try
        let inhabitedType ← mkAppM ``Inhabited #[idxType]
        match ← trySynthInstance inhabitedType with
        | .some _ => pure #[← mkAppM ``default #[idxType]]
        | _       => pure #[]
      catch _ =>
        pure #[]

private def closeIndAssumptionGoal : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let proof ← goal.withContext <| runTermElab do
    let target ← whnf target
    unless target.getAppFn.constName? == some ``IndProof do
      throwError "game_hopping_reduce_assumption expected an IndProof goal"
    let args := target.getAppArgs
    if _ : 11 < args.size then
      let OpI    := args[0]!
      let IIdx   := args[1]!
      let WIdx   := args[2]!
      let Op     := args[3]!
      let evalOp := args[4]!
      let IndAs  := args[5]!
      let WinAs  := args[6]!
      let q_b    := args[7]!
      for idx in ← ccIndexCandidates IIdx do
        let cand ← withTransparency .all <|
          mkAppOptM ``IndProof.assumption
            #[some OpI, some IIdx, some WIdx, some Op, some evalOp, some IndAs, some WinAs,
              some idx, some q_b]
        if ← withTransparency .all <| isDefEq (← inferType cand) target then
          return cand
      throwError "game_hopping_reduce_assumption could not find a matching assumption index"
    else
      throwError "game_hopping_reduce_assumption expected an IndProof goal"
  goal.assign proof
  replaceMainGoal []

/-- Discharge goals of the form `r.apply evalOp o₁ ≈ r.apply evalOp o₂` or `o₁ ≈ o₂`
when `(o₁, o₂)` (or `(o₂, o₁)`) is an assumption in `IndAs`. -/
elab "game_hopping_reduce_assumption" : tactic => do
  -- 1. Try direct assumption (forward)
  let s0 ← saveState
  try
    closeIndAssumptionGoal
    return
  catch _ => restoreState s0
  -- 2. Try direct assumption (symm)
  let s1 ← saveState
  try
    evalTactic (← `(tactic| refine IndProof.symm _ ?_))
    closeIndAssumptionGoal
    return
  catch _ => restoreState s1
  -- 3. Try reductionTop + assumption (forward)
  let s2 ← saveState
  try
    evalTactic (← `(tactic| refine IndProof.reductionTop _ _ ?_))
    closeIndAssumptionGoal
    return
  catch _ => restoreState s2
  -- 4. Try reductionTop + symm + assumption
  let s3 ← saveState
  try
    evalTactic (← `(tactic| refine IndProof.reductionTop _ _ ?_))
    evalTactic (← `(tactic| refine IndProof.symm _ ?_))
    closeIndAssumptionGoal
    return
  catch _ =>
    restoreState s3
    throwError "game_hopping_reduce_assumption could not match any assumption in IndAs"

private def checkIndEndpoints (first last : TSyntax `term) : TacticM Unit := do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  goal.withContext <| runTermElab do
    let target ← whnf target
    unless target.getAppFn.constName? == some ``IndProof do
      throwError "game_hopping expected an IndProof goal"
    let args := target.getAppArgs
    if _ : 11 < args.size then
      let oStart := args[10]!
      let oEnd   := args[11]!
      let firstExpr ← Term.elabTermEnsuringType first (← inferType oStart)
      unless ← withTransparency .all <| isDefEq firstExpr oStart do
        throwError "game_hopping first oracle does not match the current goal"
      let lastExpr ← Term.elabTermEnsuringType last (← inferType oEnd)
      unless ← withTransparency .all <| isDefEq lastExpr oEnd do
        throwError "game_hopping final oracle does not match the current goal"
    else
      throwError "game_hopping expected an IndProof goal"

/-- `game_hopping_basic [G₀, G₁, ..., Gₙ]` splits an `IndProof` goal from `G₀` to `Gₙ` into
adjacent pairwise hops `G₀ ≈ G₁`, `G₁ ≈ G₂`, ..., `Gₙ₋₁ ≈ Gₙ`. -/
syntax "game_hopping_basic" " [" term,* "]" : tactic

/-- `game_hopping [G₀, G₁, ..., Gₙ]` splits an `IndProof` goal into adjacent hops and
automatically discharges any hop that is reflexive or a direct reduction to an assumption. -/
syntax "game_hopping" " [" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| game_hopping_basic [$chain,*]) => do
      let elems := chain.getElems
      if elems.size < 2 then
        throwError "game_hopping expected at least a start and final oracle"
      checkIndEndpoints elems[0]! elems[elems.size - 1]!
      let mids := elems.extract 1 (elems.size - 1)
      let mut goals := #[]
      for mid in mids do
        match (← getGoals) with
        | current :: rest =>
            setGoals [current]
            evalTactic (← `(tactic| refine IndProof.trans ($mid) _ ?_ ?_))
            match (← getGoals) with
            | left :: right :: [] =>
                goals := goals.push left
                setGoals (right :: rest)
            | _ =>
                throwError "game_hopping internal error: transitivity did not create two goals"
        | [] =>
            throwError "game_hopping failed: no goals"
      match (← getGoals) with
      | current :: rest =>
          setGoals (goals.toList ++ current :: rest)
      | [] =>
          setGoals goals.toList

elab_rules : tactic
  | `(tactic| game_hopping [$chain,*]) => do
      evalTactic (← `(tactic| game_hopping_basic [$chain,*]))
      evalTactic (← `(tactic| all_goals try (exact IndProof.refl _)))
      evalTactic (← `(tactic| all_goals try game_hopping_reduce_assumption))

/-- `#audit_constructive decl` inspects the axiom footprint of `decl` using `Lean.collectAxioms`
and fails if `Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, or `Lean.trustCompiler` appears.
Use this on every standalone extracted reduction bundle `*_red` to mechanically certify that the
compiled reduction program is 100% constructive and executable! -/
elab "#audit_constructive " id:ident : command => do
  let name ← liftCoreM <| realizeGlobalConstNoOverload id
  let axioms ← liftCoreM <| Lean.collectAxioms name
  let forbidden : List Name :=
    [``Classical.choice, ``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]
  let bad := axioms.toList.filter (fun ax => forbidden.contains ax)
  if !bad.isEmpty then
    throwError "Constructivity audit FAILED for `{name}`: forbidden axioms found: {bad}"
  else
    logInfo m!"Constructivity audit PASSED for `{name}` (axioms: {axioms.toList})"
