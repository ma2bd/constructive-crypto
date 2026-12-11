import ConstructiveReductions.Calculus.Composition
import Lean

/-!
# Game-Hopping Tactics (`Tactic.GameHopping`)

Provides Hopscotch-parity game-hopping proof automation together with parallel framing,
hint-driven chaining (`game_hopping [...] using [...]`), and all automation tactics from
`Tactic.Automation`:

- `obs_eq`, `obs_eq_bounded`: turn `IndProof` into `ObsEq` / `ObsEqBounded`
- `by_abstraction f`, `by_abstraction ← f`: discharge `IndProof` via `CorrectAbstraction`
- `by_rand_abstraction f`, `by_rand_abstraction ← f`: discharge `IndProof` via `CorrectAbstractionBind`
- `obs_eq_by_abstraction`, `obs_eq_by_rand_abstraction` (forward & `←`)
- `game_hopping_reduce_assumption`: automatically discharge `o₁ ≈ o₂`, `r ◇ o₁ ≈ r ◇ o₂`,
  `o₁ ‖ o_r ≈ o₂ ‖ o_r`, or `o_l ‖ o₁ ≈ o_l ‖ o₂` against any available assumption in `IndAs`
  (forward or `symm`, across `Unit`, `Bool`, `Sum`, `Prod`)
- `game_hopping_basic [G₀, ..., Gₙ]`, `game_hopping [G₀, ..., Gₙ]`, and
  `game_hopping [G₀, ..., Gₙ] using [h₁, ..., hₖ]`: multi-hop chaining with automatic discharge
  of reflexive hops, assumption/framing hops, and supplied hint lemmas
- `game_hopping_until_bad ℓ r_ext`: apply constructive Identical-Until-Bad to `WinAs ℓ`
-/

namespace ConstructiveReductions

/-- Every `OracleReduction` trivially satisfies `QueryBound r q_out .top`. -/
theorem OracleReduction.QueryBound.top {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q_out : ENat) :
    r.QueryBound q_out .top :=
  fun A _ => Comp.QueryLe.top AdversaryEffect.isOracle (r.applyToAdversary A)

/-- Convenience wrapper for `IndProof.reduction` when the inner assumption is unbounded (`.top`). -/
@[simp_sound] def IndProof.reductionTop {OpI IIdx WIdx I₁ I₂ : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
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

/-- Discharge goals of the form `o₁ ≈ o₂`, `r.apply evalOp o₁ ≈ r.apply evalOp o₂`,
`parOracle o₁ oR ≈ parOracle o₂ oR`, or `parOracle oL o₁ ≈ parOracle oL o₂` when
`(o₁, o₂)` (or `(o₂, o₁)`) is an assumption in `IndAs`. -/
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
  catch _ => restoreState s3
  -- 5-6. Try parallel framing (`IndProof.frameRight` / `frameLeft`) ONLY when both sides
  -- syntactically have head `parOracle` (avoids expensive higher-order unification on normal hops).
  let isParGoal ← do
    let g ← getMainGoal
    g.withContext do
      let t ← instantiateMVars (← g.getType)
      let args := t.getAppArgs
      if _ : 11 < args.size then
        pure (args[10]!.getAppFn.constName? == some ``parOracle &&
              args[11]!.getAppFn.constName? == some ``parOracle)
      else
        pure false
  if isParGoal then
    let s4 ← saveState
    try
      evalTactic (← `(tactic| refine IndProof.frameRight ?_ _))
      closeIndAssumptionGoal
      return
    catch _ => restoreState s4
    let s5 ← saveState
    try
      evalTactic (← `(tactic| refine IndProof.frameRight (IndProof.symm _ ?_) _))
      closeIndAssumptionGoal
      return
    catch _ => restoreState s5
    let s6 ← saveState
    try
      evalTactic (← `(tactic| refine IndProof.frameLeft _ ?_))
      closeIndAssumptionGoal
      return
    catch _ => restoreState s6
    let s7 ← saveState
    try
      evalTactic (← `(tactic| refine IndProof.frameLeft _ (IndProof.symm _ ?_)))
      closeIndAssumptionGoal
      return
    catch _ => restoreState s7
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

/-- Helper: reduce a single outer `IndGame.left`/`IndGame.right` projection without unfolding
the underlying `OracleImpl` definition. -/
private def reduceIndGameProj (x : Expr) : MetaM Expr := do
  let x' ← instantiateMVars x
  match x' with
  | .proj ``IndGame idx s =>
      let s' ← whnf s
      if s'.isAppOfArity ``IndGame.mk 4 then
        pure s'.getAppArgs[2 + idx]!
      else
        pure x'
  | _ =>
      if x'.getAppFn.constName? == some ``IndGame.left && x'.getAppArgs.size == 3 then
        let s' ← whnf x'.getAppArgs[2]!
        if s'.isAppOfArity ``IndGame.mk 4 then pure s'.getAppArgs[2]! else pure x'
      else if x'.getAppFn.constName? == some ``IndGame.right && x'.getAppArgs.size == 3 then
        let s' ← whnf x'.getAppArgs[2]!
        if s'.isAppOfArity ``IndGame.mk 4 then pure s'.getAppArgs[3]! else pure x'
      else
        pure x'

/-- Extract `(kind, ho₁, ho₂)` from the type of a hint term `h`, handling both unexpanded
`IndProof` / `ObsEq` / `ObsEqBounded` / `ObsClose` and the `forallE`-expanded form produced
when `elabTerm` instantiates the leading implicit `{OpI} {Op}` of `ObsClose`. -/
private def extractHintEndpoints (ty : Expr) : MetaM (Option (Name × Expr × Expr)) := do
  let ty ← instantiateMVars ty
  let head := ty.getAppFn.constName?
  let hArgs := ty.getAppArgs
  match head with
  | some ``ObsEq =>
      if _ : 3 < hArgs.size then pure (some (``ObsEq, hArgs[2]!, hArgs[3]!)) else pure none
  | some ``ObsEqBounded =>
      if _ : 3 < hArgs.size then pure (some (``ObsEqBounded, hArgs[2]!, hArgs[3]!)) else pure none
  | some ``ObsClose =>
      if _ : 3 < hArgs.size then pure (some (``ObsClose, hArgs[2]!, hArgs[3]!)) else pure none
  | some ``IndProof =>
      if _ : 11 < hArgs.size then pure (some (``IndProof, hArgs[10]!, hArgs[11]!)) else pure none
  | _ =>
      -- Handle `∀ (evalOp : ...) (D : ...) (_ : AdversaryQueryLe q D), unsignedAdvantage evalOp D o₁ o₂ ≤ δ`
      forallTelescope ty fun _ body => do
        let b ← instantiateMVars body
        if b.isAppOfArity ``LE.le 4 then
          let lhs := b.getAppArgs[2]!
          let lArgs := lhs.getAppArgs
          if lhs.getAppFn.constName? == some ``unsignedAdvantage && lArgs.size ≥ 8 then
            -- `unsignedAdvantage {OpI} {I} {Op} {O} evalOp D o₁ o₂`
            let ho₁ := lArgs[6]!
            let ho₂ := lArgs[7]!
            return some (``ObsClose, ho₁, ho₂)
        return none

/-- Fast, type-directed hint discharge for `game_hopping [...] using [...]`:
elaborates `h`, compares endpoints `(o₁, o₂)` at `.reducible` transparency (with single-step
`IndGame.left`/`right` projection reduction, never unfolding large `OracleImpl` bodies on
non-matching hops!), and applies the matching forward or symmetric wrapper. -/
private def tryHintTerm (h : TSyntax `term) : TacticM Unit := do
  let goal ← getMainGoal
  let matched : Option (Name × Bool) ← goal.withContext do
    let target ← instantiateMVars (← goal.getType)
    let tArgs := target.getAppArgs
    if _ : 11 < tArgs.size then
      let go₁ ← reduceIndGameProj tArgs[10]!
      let go₂ ← reduceIndGameProj tArgs[11]!
      let e ← Term.elabTerm h none
      Term.synthesizeSyntheticMVars (postpone := .yes)
      let ty ← instantiateMVars (← inferType e)
      let some (kind, ho₁Raw, ho₂Raw) ← extractHintEndpoints ty | return none
      let ho₁ ← reduceIndGameProj ho₁Raw
      let ho₂ ← reduceIndGameProj ho₂Raw
      let sFwd ← Meta.saveState
      let ok1 ← withReducibleAndInstances <| isDefEq go₁ ho₁
      let ok2 ← if ok1 then withReducibleAndInstances <| isDefEq go₂ ho₂ else pure false
      sFwd.restore
      if ok1 && ok2 then
        return some (kind, false)
      let sRev ← Meta.saveState
      let rok1 ← withReducibleAndInstances <| isDefEq go₁ ho₂
      let rok2 ← if rok1 then withReducibleAndInstances <| isDefEq go₂ ho₁ else pure false
      sRev.restore
      if rok1 && rok2 then
        return some (kind, true)
      return none
    else
      return none
  match matched with
  | some (``ObsEq, false) => evalTactic (← `(tactic| exact IndProof.ofObsEq $h))
  | some (``ObsEq, true)  => evalTactic (← `(tactic| exact IndProof.ofObsEq (ObsClose.symm $h)))
  | some (``ObsEqBounded, false) => evalTactic (← `(tactic| exact IndProof.ofObsEqBounded $h))
  | some (``ObsEqBounded, true)  => evalTactic (← `(tactic| exact IndProof.ofObsEqBounded (ObsClose.symm $h)))
  | some (``ObsClose, false) =>
      evalTactic (← `(tactic|
        first
        | exact IndProof.ofObsEq $h
        | exact IndProof.ofObsEqBounded $h
        | exact IndProof.ofObsClose $h))
  | some (``ObsClose, true) =>
      evalTactic (← `(tactic|
        first
        | exact IndProof.ofObsEq (ObsClose.symm $h)
        | exact IndProof.ofObsEqBounded (ObsClose.symm $h)
        | exact IndProof.ofObsClose (ObsClose.symm $h)))
  | some (``IndProof, false) => evalTactic (← `(tactic| exact $h))
  | some (``IndProof, true)  => evalTactic (← `(tactic| exact IndProof.symm _ $h))
  | _ => throwError "hint does not match hop endpoints"

/-- `game_hopping_basic [G₀, G₁, ..., Gₙ]` splits an `IndProof` goal from `G₀` to `Gₙ` into
adjacent pairwise hops `G₀ ≈ G₁`, `G₁ ≈ G₂`, ..., `Gₙ₋₁ ≈ Gₙ`. -/
syntax "game_hopping_basic" " [" term,* "]" : tactic

/-- `game_hopping [G₀, G₁, ..., Gₙ]` splits an `IndProof` goal into adjacent hops and
automatically discharges any hop that is reflexive or a direct/framed reduction to an assumption.
With optional `using [h₁, ..., hₖ]`, also tries discharging remaining hops with the supplied
`IndProof` / `ObsEq` / `ObsClose` hints (in either direction). -/
syntax "game_hopping" " [" term,* "]" (" using " "[" term,* "]")? : tactic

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
  | `(tactic| game_hopping [$chain,*] using [$hints,*]) => do
      evalTactic (← `(tactic| game_hopping [$chain,*]))
      for h in hints.getElems do
        let rem ← getGoals
        let mut nextGoals := #[]
        for g in rem do
          setGoals [g]
          let s ← saveState
          try
            tryHintTerm h
            nextGoals := nextGoals ++ (← getGoals).toArray
          catch _ =>
            restoreState s
            nextGoals := nextGoals.push g
        setGoals nextGoals.toList
