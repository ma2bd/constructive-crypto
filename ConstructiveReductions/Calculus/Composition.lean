import ConstructiveReductions.Calculus.Soundness
import ConstructiveReductions.Tactic.GameHopping

/-!
# Composable Resources, State-Separating Framing & Maurer's Constructive Cryptography (`ConstructiveReductions.Calculus.Composition`)

Bridges `ConstructiveReductions` directly to **Maurer's Constructive Cryptography (CC / CryptHOL)**
and **SSProve (State-Separating Proofs)** while preserving **zero-`Classical.choice`** executable
protocols, simulators, framing reductions, and concrete rational bounds:

1. **Disjoint Sum Interface & Parallel Resource Product**:
   - `SumSpec O₁ O₂`: tagged disjoint union of two oracle interfaces (`I₁ ⊕ I₂`).
   - `parOracle o₁ o₂` (notation `o₁ ‖ o₂`): state-separating parallel composition of two
     independent `OracleImpl`s with private disjoint state `o₁.stateType × o₂.stateType`.
2. **Executable Resources & Zero-`Classical.choice` Parallel Converters**:
   - `ComputableOracleImpl Op O`: executable resource whose initialization and step transitions
     are explicit `Comp` programs.
   - `OracleReduction.frameRight`, `OracleReduction.frameLeft`: state-separating framing reductions
     that run a computable sibling resource locally while forwarding the other interface.
   - `OracleReduction.parLeft`, `OracleReduction.parRight`, `OracleReduction.par`: parallel
     converter wiring (`π₁ ‖ id`, `id ‖ π₂`, `π₁ ‖ π₂`) with **zero `Classical.choice`**.
3. **Algebraic Laws & SSProve Framing**:
   - `OracleReduction.compose_apply_obsEq`: `(r₁.compose r₂) ◇ o ≈ r₂ ◇ (r₁ ◇ o)`.
   - `OracleReduction.frameRight_apply_obsEq` / `frameLeft_apply_obsEq`: exact framing equivalences.
   - `OracleReduction.parLeft_apply_parOracle_obsEq` / `parRight_apply_parOracle_obsEq` /
     `par_apply_parOracle_obsEq`: parallel converter distribution laws.
   - `OracleReduction.parLeft_parRight_comm_obsEq`: automatic interface commutation for converters
     acting on disjoint interfaces!
   - `IndProof.frameRight`, `IndProof.frameLeft`, `IndProof.par`: SSProve parallel framing and
     parallel composition on `IndProof` trees.
4. **Maurer's Constructive Cryptography (`Constructs`)**:
   - `Constructs evalOp IndAs WinAs q real ideal`: packages an executable protocol converter `π`,
     an executable simulator converter `σ`, and a constructive `IndProof` that `π ◇ real ≈ σ ◇ ideal`.
   - `Constructs.frameRight`, `Constructs.frameLeft`, `Constructs.composeSeq`, and
     `Constructs.composePar`: algebraic CC composition theorems yielding explicit composed
     protocols, simulators, and reductions!
-/

namespace ConstructiveReductions

/-! ## 1. Disjoint Sum Specification & State-Separating Parallel Resource Product -/

/-- Disjoint sum of two oracle specifications (`I₁ ⊕ I₂`): `.inl q₁` queries `O₁`, `.inr q₂` queries `O₂`. -/
abbrev SumSpec {I₁ I₂ : Type} (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂) : OracleSpec (I₁ ⊕ I₂) :=
  fun
    | .inl q₁ => O₁ q₁
    | .inr q₂ => O₂ q₂

/-- **State-Separating Parallel Resource Product (`parOracle`)**:
runs `o₁` and `o₂` side by side with completely disjoint private states `o₁.stateType × o₂.stateType`.
Queries on `.inl q₁` touch only `o₁`'s state; queries on `.inr q₂` touch only `o₂`'s state. -/
def parOracle {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (o₁ : OracleImpl O₁) (o₂ : OracleImpl O₂) : OracleImpl (SumSpec O₁ O₂) where
  stateType := o₁.stateType × o₂.stateType
  initialState :=
    o₁.initialState.bind fun s₁ =>
    o₂.initialState.map fun s₂ => (s₁, s₂)
  queries q st :=
    match q with
    | .inl q₁ => (o₁.queries q₁ st.1).map fun (r, s₁') => (r, (s₁', st.2))
    | .inr q₂ => (o₂.queries q₂ st.2).map fun (r, s₂') => (r, (st.1, s₂'))

/-! ## 2. Executable Resources (`ComputableOracleImpl`) -/

/-- An executable oracle/resource implementation over primitive operations `Op`: both `initialState`
and `queries` are explicit `Comp` programs, so framing reductions can simulate sibling resources
with **zero `Classical.choice`**! -/
structure ComputableOracleImpl {OpI I : Type} (Op : OracleSpec OpI) (O : OracleSpec I) where
  /-- State type of a single oracle/resource instance. -/
  stateType : Type
  /-- Executable program sampling the initial state (using only `Op` and `RandSpec`). -/
  initialState : AdversaryComp Op EmptySpec stateType
  /-- Executable step transition taking a query and current state to `(response, nextState)`. -/
  queries : (q : I) → stateType → AdversaryComp Op EmptySpec (O q × stateType)

/-- Interpret a `ComputableOracleImpl` semantically as an `OracleImpl O`. -/
def ComputableOracleImpl.toOracleImpl {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (c : ComputableOracleImpl Op O) : OracleImpl O where
  stateType := c.stateType
  initialState :=
    (OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c.initialState ()).map Prod.fst
  queries q s :=
    (OracleReduction.evalAdversaryState evalOp (fun q' => Empty.elim q') (c.queries q s) ()).map Prod.fst

/-- Helper: lift an `AdversaryComp Op EmptySpec α` (using only `Op` and `RandSpec`) into
`AdversaryComp Op O₁ α` (zero inner oracle queries). -/
def liftEmptyToAdversary {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {α : Type} :
    AdversaryComp Op EmptySpec α → AdversaryComp Op O₁ α
  | .pure a => .pure a
  | .call (.oracle q) _ => Empty.elim q
  | .call (.rand r) k => .call (.rand r) (fun x => liftEmptyToAdversary (k x))
  | .call (.op p) k => .call (.op p) (fun x => liftEmptyToAdversary (k x))

/-- Helper: lift an `AdversaryComp Op EmptySpec α` into a stateless `ReductionComp Op O₁ S α`
(zero inner oracle queries, zero state accesses). -/
def liftEmptyToReduction {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {S α : Type} :
    AdversaryComp Op EmptySpec α → ReductionComp Op O₁ S α
  | .pure a => .pure a
  | .call (.oracle q) _ => Empty.elim q
  | .call (.rand r) k => .call (.rand r) (fun x => liftEmptyToReduction (k x))
  | .call (.op p) k => .call (.op p) (fun x => liftEmptyToReduction (k x))

/-- `liftEmptyToAdversary` makes zero oracle queries. -/
theorem liftEmptyToAdversary_queryLe {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {α : Type} (c : AdversaryComp Op EmptySpec α) :
    AdversaryQueryLe (.ofNat 0) (liftEmptyToAdversary (O₁ := O₁) c) := by
  induction c with
  | pure a => exact .pure a
  | call i k ih =>
    cases i with
    | oracle q => exact Empty.elim q
    | rand r => exact Comp.QueryLe.callFree (AdversaryEffect.rand r) _ rfl ih
    | op p => exact Comp.QueryLe.callFree (AdversaryEffect.op p) _ rfl ih

/-- `liftEmptyToReduction` makes zero inner oracle queries. -/
theorem liftEmptyToReduction_queryLe {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S α : Type} (c : AdversaryComp Op EmptySpec α) :
    Comp.QueryLe ReductionEffect.isOracle (.ofNat 0) (liftEmptyToReduction (O₁ := O₁) (S := S) c) := by
  induction c with
  | pure a => exact .pure a
  | call i k ih =>
    cases i with
    | oracle q => exact Empty.elim q
    | rand r => exact Comp.QueryLe.callFree (ReductionEffect.rand r) _ rfl ih
    | op p => exact Comp.QueryLe.callFree (ReductionEffect.op p) _ rfl ih

private theorem evalAdversaryState_liftEmpty {OpI I₁ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} (evalOp : OpEval Op) (o₁ : OracleImpl O₁) {α : Type}
    (c : AdversaryComp Op EmptySpec α) (s₁ : o₁.stateType) :
    OracleReduction.evalAdversaryState evalOp o₁.queries (liftEmptyToAdversary c) s₁ =
    ((OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c ()).map Prod.fst).map
      (fun a => (a, s₁)) := by
  induction c with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | oracle q => exact Empty.elim q
    | op p => exact ih (evalOp p)
    | rand r =>
      simp only [liftEmptyToAdversary, OracleReduction.evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x

private theorem evalReduction_bind_aux {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) {S α β : Type}
    (c₁ : ReductionComp Op O₁ S α) (c₂ : α → ReductionComp Op O₁ S β)
    (st : S × o₁.stateType) :
    OracleReduction.evalReduction evalOp o₁.queries (c₁.bind c₂) st =
    (OracleReduction.evalReduction evalOp o₁.queries c₁ st).bind fun t =>
      OracleReduction.evalReduction evalOp o₁.queries (c₂ t.1) t.2 := by
  induction c₁ generalizing st with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [Comp.bind, OracleReduction.evalReduction, Dist.bind_assoc]
      apply congrArg (Dist.bind (o₁.queries q₁ st.2))
      funext ⟨r, s₁'⟩; exact ih r (st.1, s₁')
    | rand r =>
      simp only [Comp.bind, OracleReduction.evalReduction, Dist.bind_assoc]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x st
    | op p => exact ih (evalOp p) st
    | getState => exact ih st.1 st
    | setState sR' => exact ih () (sR', st.2)

private theorem evalReduction_liftEmpty {OpI I₁ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} (evalOp : OpEval Op) (o₁ : OracleImpl O₁) {S α : Type}
    (c : AdversaryComp Op EmptySpec α) (st : S × o₁.stateType) :
    OracleReduction.evalReduction evalOp o₁.queries (liftEmptyToReduction c) st =
    ((OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c ()).map Prod.fst).map
      (fun a => (a, st)) := by
  induction c with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | oracle q => exact Empty.elim q
    | op p => exact ih (evalOp p)
    | rand r =>
      simp only [liftEmptyToReduction, OracleReduction.evalReduction,
        OracleReduction.evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x

/-- Parallel product of two `ComputableOracleImpl`s. -/
def ComputableOracleImpl.par {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (c₁ : ComputableOracleImpl Op O₁) (c₂ : ComputableOracleImpl Op O₂) :
    ComputableOracleImpl Op (SumSpec O₁ O₂) where
  stateType := c₁.stateType × c₂.stateType
  initialState := c₁.initialState.bind fun s₁ => c₂.initialState.map fun s₂ => (s₁, s₂)
  queries q st :=
    match q with
    | .inl q₁ => (c₁.queries q₁ st.1).map fun (r, s₁') => (r, (s₁', st.2))
    | .inr q₂ => (c₂.queries q₂ st.2).map fun (r, s₂') => (r, (st.1, s₂'))

/-! ## 3. Zero-`Classical.choice` Framing & Parallel Converter Combinators -/

namespace OracleReduction

/-- **SSProve Right-Framing Reduction (`frameRight`)**:
simulates a computable right sibling resource `c₂` locally while forwarding `.inl` queries to `O₁`.
Zero `Classical.choice`! -/
def frameRight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    (O₁ : OracleSpec I₁) {O₂ : OracleSpec I₂}
    (c₂ : ComputableOracleImpl Op O₂) : OracleReduction Op O₁ (SumSpec O₁ O₂) where
  stateType    := c₂.stateType
  initialState := liftEmptyToAdversary c₂.initialState
  queries q :=
    match q with
    | .inl q₁ => ReductionComp.query q₁
    | .inr q₂ =>
      ReductionComp.get.bind fun s₂ =>
      (liftEmptyToReduction (c₂.queries q₂ s₂)).bind fun p =>
      (ReductionComp.set p.2).bind fun _ =>
      Comp.pure p.1

/-- **SSProve Left-Framing Reduction (`frameLeft`)**:
simulates a computable left sibling resource `c₁` locally while forwarding `.inr` queries to `O₂`.
Zero `Classical.choice`! -/
def frameLeft {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} (c₁ : ComputableOracleImpl Op O₁)
    (O₂ : OracleSpec I₂) : OracleReduction Op O₂ (SumSpec O₁ O₂) where
  stateType    := c₁.stateType
  initialState := liftEmptyToAdversary c₁.initialState
  queries q :=
    match q with
    | .inl q₁ =>
      ReductionComp.get.bind fun s₁ =>
      (liftEmptyToReduction (c₁.queries q₁ s₁)).bind fun p =>
      (ReductionComp.set p.2).bind fun _ =>
      Comp.pure p.1
    | .inr q₂ => ReductionComp.query q₂

/-- Lift an `AdversaryComp Op O₁ α` into `AdversaryComp Op (SumSpec O₁ O₂) α` (queries `.inl`). -/
def liftAdvLeft {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {α : Type} :
    AdversaryComp Op O₁ α → AdversaryComp Op (SumSpec O₁ O₂) α
  | .pure a => .pure a
  | .call (.oracle q₁) k => .call (.oracle (.inl q₁)) (fun r => liftAdvLeft (k r))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftAdvLeft (k x))
  | .call (.op p) k => .call (.op p) (fun y => liftAdvLeft (k y))

/-- Lift an `AdversaryComp Op O₂ α` into `AdversaryComp Op (SumSpec O₁ O₂) α` (queries `.inr`). -/
def liftAdvRight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {α : Type} :
    AdversaryComp Op O₂ α → AdversaryComp Op (SumSpec O₁ O₂) α
  | .pure a => .pure a
  | .call (.oracle q₂) k => .call (.oracle (.inr q₂)) (fun r => liftAdvRight (k r))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftAdvRight (k x))
  | .call (.op p) k => .call (.op p) (fun y => liftAdvRight (k y))

/-- Lift a `ReductionComp Op O₁ S α` into `ReductionComp Op (SumSpec O₁ O₂) S α` (queries `.inl`). -/
def liftRedLeft {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S α : Type} :
    ReductionComp Op O₁ S α → ReductionComp Op (SumSpec O₁ O₂) S α
  | .pure a => .pure a
  | .call (.oracle q₁) k => .call (.oracle (.inl q₁)) (fun r => liftRedLeft (k r))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftRedLeft (k x))
  | .call (.op p) k => .call (.op p) (fun y => liftRedLeft (k y))
  | .call .getState k => .call .getState (fun s => liftRedLeft (k s))
  | .call (.setState s') k => .call (.setState s') (fun u => liftRedLeft (k u))

/-- Lift a `ReductionComp Op O₂ S α` into `ReductionComp Op (SumSpec O₁ O₂) S α` (queries `.inr`). -/
def liftRedRight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S α : Type} :
    ReductionComp Op O₂ S α → ReductionComp Op (SumSpec O₁ O₂) S α
  | .pure a => .pure a
  | .call (.oracle q₂) k => .call (.oracle (.inr q₂)) (fun r => liftRedRight (k r))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftRedRight (k x))
  | .call (.op p) k => .call (.op p) (fun y => liftRedRight (k y))
  | .call .getState k => .call .getState (fun s => liftRedRight (k s))
  | .call (.setState s') k => .call (.setState s') (fun u => liftRedRight (k u))

/-- **Left Parallel Converter (`parLeft`, Maurer's `r₁ ‖ id`)**:
applies converter `r₁` to the `.inl` interface while passing `.inr` queries straight through. -/
def parLeft {OpI I₁ I₁' I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₁' : OracleSpec I₁'}
    (r₁ : OracleReduction Op O₁ O₁') (O₂ : OracleSpec I₂) :
    OracleReduction Op (SumSpec O₁ O₂) (SumSpec O₁' O₂) where
  stateType    := r₁.stateType
  initialState := liftAdvLeft r₁.initialState
  queries q :=
    match q with
    | .inl q₁' => liftRedLeft (r₁.queries q₁')
    | .inr q₂  => ReductionComp.query (O := SumSpec O₁ O₂) (Sum.inr q₂)

/-- **Right Parallel Converter (`parRight`, Maurer's `id ‖ r₂`)**:
applies converter `r₂` to the `.inr` interface while passing `.inl` queries straight through. -/
def parRight {OpI I₁ I₂ I₂' : Type} {Op : OracleSpec OpI}
    (O₁ : OracleSpec I₁) {O₂ : OracleSpec I₂} {O₂' : OracleSpec I₂'}
    (r₂ : OracleReduction Op O₂ O₂') :
    OracleReduction Op (SumSpec O₁ O₂) (SumSpec O₁ O₂') where
  stateType    := r₂.stateType
  initialState := liftAdvRight r₂.initialState
  queries q :=
    match q with
    | .inl q₁  => ReductionComp.query (O := SumSpec O₁ O₂) (Sum.inl q₁)
    | .inr q₂' => liftRedRight (r₂.queries q₂')

/-- Lift a `ReductionComp Op O S₁ α` to operate on the first component of `S₁ × S₂`. -/
def liftStateLeft {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    {S₁ S₂ α : Type} : ReductionComp Op O S₁ α → ReductionComp Op O (S₁ × S₂) α
  | .pure a => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => liftStateLeft (k r))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftStateLeft (k x))
  | .call (.op p) k => .call (.op p) (fun y => liftStateLeft (k y))
  | .call .getState k => .call .getState (fun s => liftStateLeft (k s.1))
  | .call (.setState s₁') k =>
    .call .getState (fun s => .call (.setState (s₁', s.2)) (fun u => liftStateLeft (k u)))

/-- **Parallel Converter Product (`par`, Maurer's `r₁ ‖ r₂` / SSProve's `P ‖ Q`)**:
applies `r₁` to `.inl` and `r₂` to `.inr` with disjoint private state `r₁.stateType × r₂.stateType`. -/
def par {OpI I₁ I₁' I₂ I₂' : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₁' : OracleSpec I₁'} {O₂ : OracleSpec I₂} {O₂' : OracleSpec I₂'}
    (r₁ : OracleReduction Op O₁ O₁') (r₂ : OracleReduction Op O₂ O₂') :
    OracleReduction Op (SumSpec O₁ O₂) (SumSpec O₁' O₂') where
  stateType    := r₁.stateType × r₂.stateType
  initialState :=
    (liftAdvLeft r₁.initialState).bind fun s₁ =>
    (liftAdvRight r₂.initialState).map fun s₂ => (s₁, s₂)
  queries q :=
    match q with
    | .inl q₁' => liftStateLeft (liftRedLeft (r₁.queries q₁'))
    | .inr q₂' => liftStateRight (liftRedRight (r₂.queries q₂'))

#audit_constructive frameRight
#audit_constructive frameLeft
#audit_constructive parLeft
#audit_constructive parRight
#audit_constructive par

/-! ## 4. Query-Bound Preservation & Exact Algebraic Equivalences -/

/-- `frameRight O₁ c₂` makes at most `1` inner `O₁` query per outer query (`QueryBound q q`). -/
theorem frameRight_queryBound {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    (O₁ : OracleSpec I₁) {O₂ : OracleSpec I₂}
    (c₂ : ComputableOracleImpl Op O₂) (q : ENat) :
    (frameRight O₁ c₂).QueryBound q q := by
  cases q with
  | top => exact QueryBound.toTop _ .top
  | ofNat n =>
    intro Out A hA
    have hlin := QueryBound.linear (frameRight O₁ c₂) 0 1
      (liftEmptyToAdversary_queryLe c₂.initialState)
      (fun q₂ => by
        cases q₂ with
        | inl q₁ =>
          change Comp.QueryLe ReductionEffect.isOracle (ENat.ofNat 0 + 1) _
          exact Comp.QueryLe.callCount (count := ReductionEffect.isOracle)
            (ReductionEffect.oracle q₁) Comp.pure rfl (fun _ => Comp.QueryLe.pure _)
        | inr q₂' =>
          dsimp only [frameRight, ReductionComp.get, ReductionComp.set]
          refine Comp.QueryLe.mono ?_ (ENat.le.ofNat (Nat.zero_le 1))
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree ReductionEffect.getState _ rfl (fun _ => .pure _)) (fun s₂ => ?_)
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (liftEmptyToReduction_queryLe (c₂.queries q₂' s₂)) (fun p => ?_)
          exact Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree (ReductionEffect.setState p.2) _ rfl (fun _ => .pure _))
            (fun _ => .pure p.1))
      n A hA
    have hsimp : ENat.ofNat (0 + n * 1) = ENat.ofNat n := by congr 1; omega
    rwa [hsimp] at hlin

/-- `frameLeft c₁ O₂` makes at most `1` inner `O₂` query per outer query (`QueryBound q q`). -/
theorem frameLeft_queryBound {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} (c₁ : ComputableOracleImpl Op O₁)
    (O₂ : OracleSpec I₂) (q : ENat) :
    (frameLeft c₁ O₂).QueryBound q q := by
  cases q with
  | top => exact QueryBound.toTop _ .top
  | ofNat n =>
    intro Out A hA
    have hlin := QueryBound.linear (frameLeft c₁ O₂) 0 1
      (liftEmptyToAdversary_queryLe c₁.initialState)
      (fun q₂ => by
        cases q₂ with
        | inr q₂' =>
          change Comp.QueryLe ReductionEffect.isOracle (ENat.ofNat 0 + 1) _
          exact Comp.QueryLe.callCount (count := ReductionEffect.isOracle)
            (ReductionEffect.oracle q₂') Comp.pure rfl (fun _ => Comp.QueryLe.pure _)
        | inl q₁ =>
          dsimp only [frameLeft, ReductionComp.get, ReductionComp.set]
          refine Comp.QueryLe.mono ?_ (ENat.le.ofNat (Nat.zero_le 1))
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree ReductionEffect.getState _ rfl (fun _ => .pure _)) (fun s₁ => ?_)
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (liftEmptyToReduction_queryLe (c₁.queries q₁ s₁)) (fun p => ?_)
          exact Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree (ReductionEffect.setState p.2) _ rfl (fun _ => .pure _))
            (fun _ => .pure p.1))
      n A hA
    have hsimp : ENat.ofNat (0 + n * 1) = ENat.ofNat n := by congr 1; omega
    rwa [hsimp] at hlin

/-- **Exact Framing Equivalence (Right)**:
`(frameRight O₁ c₂) ◇ o₁ ≈ o₁ ‖ c₂.toOracleImpl evalOp`. -/
theorem frameRight_apply_obsEq {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) (c₂ : ComputableOracleImpl Op O₂) :
    ObsEq ((frameRight O₁ c₂).apply evalOp o₁) (parOracle o₁ (c₂.toOracleImpl evalOp)) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction ((frameRight O₁ c₂).apply evalOp o₁)
    (parOracle o₁ (c₂.toOracleImpl evalOp))
    (fun p : c₂.stateType × o₁.stateType => (p.2, p.1)) ⟨?_, ?_⟩ evalOp' D hD
  · simp only [OracleReduction.apply, frameRight, parOracle, ComputableOracleImpl.toOracleImpl,
      Dist.map_bind]
    apply congrArg (Dist.bind o₁.initialState)
    funext s₁
    rw [evalAdversaryState_liftEmpty, Dist.map_map, Dist.map_map]
  · intro q ⟨s₂, s₁⟩
    dsimp only [frameRight] at s₂
    cases q with
    | inl q₁ =>
      simp only [OracleReduction.apply, frameRight, parOracle, ReductionComp.query, Comp.query,
        OracleReduction.evalReduction, mapSecond, Dist.map, Dist.bind_assoc, Dist.pure_bind]
    | inr q₂ =>
      simp only [OracleReduction.apply, frameRight, parOracle, ComputableOracleImpl.toOracleImpl,
        ReductionComp.get, ReductionComp.set, Comp.query, Comp.bind, OracleReduction.evalReduction]
      rw [evalReduction_bind_aux, evalReduction_liftEmpty]
      simp only [Dist.bind_map, Dist.map_bind, OracleReduction.evalReduction,
        Dist.map_pure, mapSecond, Dist.map_map]
      rfl

/-- **Exact Framing Equivalence (Left)**:
`(frameLeft c₁ O₂) ◇ o₂ ≈ c₁.toOracleImpl evalOp ‖ o₂`. -/
theorem frameLeft_apply_obsEq {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (c₁ : ComputableOracleImpl Op O₁) (o₂ : OracleImpl O₂) :
    ObsEq ((frameLeft c₁ O₂).apply evalOp o₂) (parOracle (c₁.toOracleImpl evalOp) o₂) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction ((frameLeft c₁ O₂).apply evalOp o₂)
    (parOracle (c₁.toOracleImpl evalOp) o₂)
    (id : c₁.stateType × o₂.stateType → c₁.stateType × o₂.stateType) ⟨?_, ?_⟩ evalOp' D hD
  · simp only [OracleReduction.apply, frameLeft, parOracle, ComputableOracleImpl.toOracleImpl,
      Dist.map_id]
    have hcomm : o₂.initialState.bind (fun s₂ =>
        ((evalAdversaryState evalOp (fun q => Empty.elim q) c₁.initialState ()).map Prod.fst).map
          (fun s₁ => (s₁, s₂))) =
      ((evalAdversaryState evalOp (fun q => Empty.elim q) c₁.initialState ()).map Prod.fst).bind
        (fun s₁ => o₂.initialState.map fun s₂ => (s₁, s₂)) := by
      simp only [Dist.map, Dist.bind_assoc, Dist.pure_bind]
      rw [Dist.bind_comm]
    rw [← hcomm]
    apply congrArg (Dist.bind o₂.initialState)
    funext s₂
    rw [evalAdversaryState_liftEmpty]
  · intro q ⟨s₁, s₂⟩
    dsimp only [frameLeft] at s₁
    cases q with
    | inl q₁ =>
      simp only [OracleReduction.apply, frameLeft, parOracle, ComputableOracleImpl.toOracleImpl,
        ReductionComp.get, ReductionComp.set, Comp.query, Comp.bind, OracleReduction.evalReduction]
      rw [evalReduction_bind_aux, evalReduction_liftEmpty]
      simp only [Dist.bind_map, Dist.map_bind, OracleReduction.evalReduction,
        Dist.map_pure, mapSecond, Dist.map_map, id]
      rfl
    | inr q₂ =>
      simp only [OracleReduction.apply, frameLeft, parOracle, ReductionComp.query, Comp.query,
        OracleReduction.evalReduction, mapSecond, id, Dist.map, Dist.bind_assoc, Dist.pure_bind]
      rfl

/-- Helper: `evalAdversaryState` of `liftAdvLeft` on `parOracle o₁ o₂` touches only `o₁`. -/
private theorem evalAdversaryState_liftAdvLeft {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {α : Type}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) (o₂ : OracleImpl O₂)
    (c : AdversaryComp Op O₁ α) (s₁ : o₁.stateType) (s₂ : o₂.stateType) :
    evalAdversaryState evalOp (parOracle o₁ o₂).queries (liftAdvLeft c) (s₁, s₂) =
    (evalAdversaryState evalOp o₁.queries c s₁).map fun p => (p.1, (p.2, s₂)) := by
  induction c generalizing s₁ with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | oracle q₁ =>
      simp only [liftAdvLeft, evalAdversaryState, parOracle, Dist.bind_map, Dist.map_bind]
      apply congrArg (Dist.bind (o₁.queries q₁ s₁))
      funext ⟨r, s₁'⟩; exact ih r s₁'
    | rand rd =>
      simp only [liftAdvLeft, evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x s₁
    | op p => exact ih (evalOp p) s₁

/-- Helper: `evalAdversaryState` of `liftAdvRight` on `parOracle o₁ o₂` touches only `o₂`. -/
private theorem evalAdversaryState_liftAdvRight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {α : Type}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) (o₂ : OracleImpl O₂)
    (c : AdversaryComp Op O₂ α) (s₁ : o₁.stateType) (s₂ : o₂.stateType) :
    evalAdversaryState evalOp (parOracle o₁ o₂).queries (liftAdvRight c) (s₁, s₂) =
    (evalAdversaryState evalOp o₂.queries c s₂).map fun p => (p.1, (s₁, p.2)) := by
  induction c generalizing s₂ with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | oracle q₂ =>
      simp only [liftAdvRight, evalAdversaryState, parOracle, Dist.bind_map, Dist.map_bind]
      apply congrArg (Dist.bind (o₂.queries q₂ s₂))
      funext ⟨r, s₂'⟩; exact ih r s₂'
    | rand rd =>
      simp only [liftAdvRight, evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x s₂
    | op p => exact ih (evalOp p) s₂

/-- Helper: `evalReduction` of `liftRedLeft` on `parOracle o₁ o₂` touches only `o₁`. -/
private theorem evalReduction_liftRedLeft {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S α : Type}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) (o₂ : OracleImpl O₂)
    (c : ReductionComp Op O₁ S α) (sR : S) (s₁ : o₁.stateType) (s₂ : o₂.stateType) :
    evalReduction evalOp (parOracle o₁ o₂).queries (liftRedLeft c) (sR, (s₁, s₂)) =
    (evalReduction evalOp o₁.queries c (sR, s₁)).map fun p => (p.1, (p.2.1, (p.2.2, s₂))) := by
  induction c generalizing sR s₁ with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | oracle q₁ =>
      simp only [liftRedLeft, evalReduction, parOracle, Dist.bind_map, Dist.map_bind]
      apply congrArg (Dist.bind (o₁.queries q₁ s₁))
      funext ⟨r, s₁'⟩; exact ih r sR s₁'
    | rand rd =>
      simp only [liftRedLeft, evalReduction, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x sR s₁
    | op p => exact ih (evalOp p) sR s₁
    | getState => exact ih sR sR s₁
    | setState sR' => exact ih () sR' s₁

/-- Helper: `evalReduction` of `liftRedRight` on `parOracle o₁ o₂` touches only `o₂`. -/
private theorem evalReduction_liftRedRight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S α : Type}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) (o₂ : OracleImpl O₂)
    (c : ReductionComp Op O₂ S α) (sR : S) (s₁ : o₁.stateType) (s₂ : o₂.stateType) :
    evalReduction evalOp (parOracle o₁ o₂).queries (liftRedRight c) (sR, (s₁, s₂)) =
    (evalReduction evalOp o₂.queries c (sR, s₂)).map fun p => (p.1, (p.2.1, (s₁, p.2.2))) := by
  induction c generalizing sR s₂ with
  | pure a => rfl
  | call i k ih =>
    cases i with
    | oracle q₂ =>
      simp only [liftRedRight, evalReduction, parOracle, Dist.bind_map, Dist.map_bind]
      apply congrArg (Dist.bind (o₂.queries q₂ s₂))
      funext ⟨r, s₂'⟩; exact ih r sR s₂'
    | rand rd =>
      simp only [liftRedRight, evalReduction, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x sR s₂
    | op p => exact ih (evalOp p) sR s₂
    | getState => exact ih sR sR s₂
    | setState sR' => exact ih () sR' s₂

/-- **Parallel Left Distribution (`parLeft_apply_parOracle_obsEq`)**:
`(r₁ ‖ id) ◇ (o₁ ‖ o₂) ≈ (r₁ ◇ o₁) ‖ o₂`. -/
theorem parLeft_apply_parOracle_obsEq {OpI I₁ I₁' I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₁' : OracleSpec I₁'} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r₁ : OracleReduction Op O₁ O₁')
    (o₁ : OracleImpl O₁) (o₂ : OracleImpl O₂) :
    ObsEq ((parLeft r₁ O₂).apply evalOp (parOracle o₁ o₂))
          (parOracle (r₁.apply evalOp o₁) o₂) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction ((parLeft r₁ O₂).apply evalOp (parOracle o₁ o₂))
    (parOracle (r₁.apply evalOp o₁) o₂)
    (fun st : r₁.stateType × (o₁.stateType × o₂.stateType) => ((st.1, st.2.1), st.2.2))
    ⟨?_, ?_⟩ evalOp' D hD
  · dsimp only [OracleReduction.apply, parLeft, parOracle]
    simp only [Dist.bind_assoc, Dist.bind_map, Dist.map_bind]
    apply congrArg (Dist.bind o₁.initialState)
    funext s₁
    have h1 : (fun s₂ =>
        (evalAdversaryState evalOp (parOracle o₁ o₂).queries (liftAdvLeft r₁.initialState) (s₁, s₂)).map
          (fun st : r₁.stateType × (o₁.stateType × o₂.stateType) => ((st.1, st.2.1), st.2.2))) =
      (fun s₂ =>
        (evalAdversaryState evalOp o₁.queries r₁.initialState s₁).map
          (fun p => ((p.1, p.2), s₂))) := by
      funext s₂
      rw [evalAdversaryState_liftAdvLeft, Dist.map_map]
    change o₂.initialState.bind (fun s₂ =>
        (evalAdversaryState evalOp (parOracle o₁ o₂).queries (liftAdvLeft r₁.initialState) (s₁, s₂)).map
          (fun st : r₁.stateType × (o₁.stateType × o₂.stateType) => ((st.1, st.2.1), st.2.2))) = _
    rw [h1]
    simp only [Dist.map]
    rw [Dist.bind_comm]
  · intro q ⟨sR, s₁, s₂⟩
    dsimp only [parLeft] at sR
    cases q with
    | inl q₁' =>
      change (evalReduction evalOp (parOracle o₁ o₂).queries (liftRedLeft (r₁.queries q₁')) (sR, (s₁, s₂))).map
          (mapSecond fun st : r₁.stateType × (o₁.stateType × o₂.stateType) => ((st.1, st.2.1), st.2.2)) =
        (evalReduction evalOp o₁.queries (r₁.queries q₁') (sR, s₁)).map fun p => (p.1, ((p.2.1, p.2.2), s₂))
      rw [evalReduction_liftRedLeft, Dist.map_map]
      rfl
    | inr q₂ =>
      simp only [OracleReduction.apply, parLeft, parOracle, ReductionComp.query, Comp.query,
        evalReduction, mapSecond, Dist.map, Dist.bind_assoc, Dist.pure_bind]

/-- **Parallel Right Distribution (`parRight_apply_parOracle_obsEq`)**:
`(id ‖ r₂) ◇ (o₁ ‖ o₂) ≈ o₁ ‖ (r₂ ◇ o₂)`. -/
theorem parRight_apply_parOracle_obsEq {OpI I₁ I₂ I₂' : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₂' : OracleSpec I₂'}
    (evalOp : OpEval Op) (o₁ : OracleImpl O₁) (r₂ : OracleReduction Op O₂ O₂')
    (o₂ : OracleImpl O₂) :
    ObsEq ((parRight O₁ r₂).apply evalOp (parOracle o₁ o₂))
          (parOracle o₁ (r₂.apply evalOp o₂)) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction ((parRight O₁ r₂).apply evalOp (parOracle o₁ o₂))
    (parOracle o₁ (r₂.apply evalOp o₂))
    (fun st : r₂.stateType × (o₁.stateType × o₂.stateType) => (st.2.1, (st.1, st.2.2)))
    ⟨?_, ?_⟩ evalOp' D hD
  · dsimp only [OracleReduction.apply, parRight, parOracle]
    simp only [Dist.bind_assoc, Dist.bind_map, Dist.map_bind]
    apply congrArg (Dist.bind o₁.initialState)
    funext s₁
    apply congrArg (Dist.bind o₂.initialState)
    funext s₂
    change (evalAdversaryState evalOp (parOracle o₁ o₂).queries (liftAdvRight r₂.initialState) (s₁, s₂)).map
        (fun st : r₂.stateType × (o₁.stateType × o₂.stateType) => (st.2.1, (st.1, st.2.2))) = _
    rw [evalAdversaryState_liftAdvRight, Dist.map_map]
  · intro q ⟨sR, s₁, s₂⟩
    dsimp only [parRight] at sR
    cases q with
    | inl q₁ =>
      simp only [OracleReduction.apply, parRight, parOracle, ReductionComp.query, Comp.query,
        evalReduction, mapSecond, Dist.map, Dist.bind_assoc, Dist.pure_bind]
    | inr q₂' =>
      change (evalReduction evalOp (parOracle o₁ o₂).queries (liftRedRight (r₂.queries q₂')) (sR, (s₁, s₂))).map
          (mapSecond fun st : r₂.stateType × (o₁.stateType × o₂.stateType) => (st.2.1, (st.1, st.2.2))) =
        (evalReduction evalOp o₂.queries (r₂.queries q₂') (sR, s₂)).map fun p => (p.1, (s₁, (p.2.1, p.2.2)))
      rw [evalReduction_liftRedRight, Dist.map_map]
      rfl

/-- **Sequential Converter Composition Law (`compose_apply_obsEq`)**:
`(r₁.compose r₂) ◇ o ≈ r₂ ◇ (r₁ ◇ o)` for EVERY oracle `o` (polymorphic over all `Op'`). -/
theorem compose_apply_obsEq {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (evalOp : OpEval Op) (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃)
    (o : OracleImpl O₁) :
    ObsEq ((r₁.compose r₂).apply evalOp o) (r₂.apply evalOp (r₁.apply evalOp o)) := by
  have hevalLiftRight : ∀ {S₂ α : Type} (c : ReductionComp Op O₁ r₁.stateType α)
      (s₂ : S₂) (s₁ : r₁.stateType) (so : o.stateType),
      evalReduction evalOp o.queries (liftStateRight (S₂ := S₂) c) ((s₂, s₁), so) =
      (evalReduction evalOp o.queries c (s₁, so)).map fun p => (p.1, ((s₂, p.2.1), p.2.2)) := by
    intro S₂ α c s₂ s₁ so
    induction c generalizing s₁ so with
    | pure a => rfl
    | call i k ih =>
      cases i with
      | oracle q₁ =>
        simp only [liftStateRight, evalReduction, Dist.map_bind]
        apply congrArg (Dist.bind (o.queries q₁ so))
        funext ⟨r, so'⟩; exact ih r s₁ so'
      | rand rd =>
        simp only [liftStateRight, evalReduction, Dist.map_bind]
        apply congrArg (Dist.bind (RandSpec.toDist rd))
        funext x; exact ih x s₁ so
      | op p => exact ih (evalOp p) s₁ so
      | getState => exact ih s₁ s₁ so
      | setState s₁' => exact ih () s₁' so
  have hevalThrough : ∀ {S₂ α : Type} (c : ReductionComp Op O₂ S₂ α)
      (s₂ : S₂) (s₁ : r₁.stateType) (so : o.stateType),
      (evalReduction evalOp o.queries (liftReductionThrough r₁ c) ((s₂, s₁), so)).map
        (mapSecond fun st : (S₂ × r₁.stateType) × o.stateType => (st.1.1, (st.1.2, st.2))) =
      evalReduction evalOp (r₁.apply evalOp o).queries c (s₂, (s₁, so)) := by
    intro S₂ α c s₂ s₁ so
    induction c generalizing s₂ s₁ so with
    | pure a => rfl
    | call i k ih =>
      cases i with
      | oracle q₂ =>
        simp only [liftReductionThrough, evalReduction_bind_aux, hevalLiftRight,
          OracleReduction.apply, evalReduction, Dist.bind_map, Dist.map_bind]
        apply congrArg (Dist.bind (evalReduction evalOp o.queries (r₁.queries q₂) (s₁, so)))
        funext ⟨r, s₁', so'⟩
        exact ih r s₂ s₁' so'
      | rand rd =>
        simp only [liftReductionThrough, evalReduction, Dist.map_bind]
        apply congrArg (Dist.bind (RandSpec.toDist rd))
        funext x; exact ih x s₂ s₁ so
      | op p => exact ih (evalOp p) s₂ s₁ so
      | getState => exact ih s₂ s₂ s₁ so
      | setState s₂' => exact ih () s₂' s₁ so
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction ((r₁.compose r₂).apply evalOp o) (r₂.apply evalOp (r₁.apply evalOp o))
    (fun st : (r₂.stateType × r₁.stateType) × o.stateType => (st.1.1, (st.1.2, st.2)))
    ⟨?_, ?_⟩ evalOp' D hD
  · simp only [OracleReduction.apply, OracleReduction.compose, OracleReduction.applyToAdversaryWithState,
      evalAdversaryState_bind, Dist.map_bind, Dist.bind_assoc]
    apply congrArg (Dist.bind o.initialState)
    funext so
    apply congrArg (Dist.bind (evalAdversaryState evalOp o.queries r₁.initialState so))
    funext ⟨s₁, so'⟩
    exact (goodDoubleAction_core evalOp r₁ o r₂.initialState s₁ so').symm
  · intro q₃ ⟨⟨s₂, s₁⟩, so⟩
    exact hevalThrough (r₂.queries q₃) s₂ s₁ so

end OracleReduction

/-! ## 5. SSProve State-Separating Framing Rules on `IndProof` -/

/-- **SSProve Right Framing Rule on `IndProof`**:
if `o₁` and `o₁'` are indistinguishable under `(IndAs, WinAs)`, then running ANY computable sibling
resource `c₂` in parallel (`o₁ ‖ c₂` vs `o₁' ‖ c₂`) preserves security identically via `frameRight`! -/
def IndProof.frameRight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IIdx WIdx : Type} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {q : ENat}
    {o₁ o₁' : OracleImpl O₁}
    (p : IndProof evalOp IndAs WinAs q o₁ o₁')
    (c₂ : ComputableOracleImpl Op O₂) :
    IndProof evalOp IndAs WinAs q
      (parOracle o₁ (c₂.toOracleImpl evalOp))
      (parOracle o₁' (c₂.toOracleImpl evalOp)) :=
  IndProof.trans ((OracleReduction.frameRight O₁ c₂).apply evalOp o₁) q
    (IndProof.ofObsEq (ObsClose.symm (OracleReduction.frameRight_apply_obsEq evalOp o₁ c₂)))
    (IndProof.trans ((OracleReduction.frameRight O₁ c₂).apply evalOp o₁') q
      (IndProof.reduction (OracleReduction.frameRight O₁ c₂) q q
        (OracleReduction.frameRight_queryBound O₁ c₂ q) p)
      (IndProof.ofObsEq (OracleReduction.frameRight_apply_obsEq evalOp o₁' c₂)))

/-- **SSProve Left Framing Rule on `IndProof`**:
if `o₂` and `o₂'` are indistinguishable under `(IndAs, WinAs)`, then running ANY computable sibling
resource `c₁` in parallel (`c₁ ‖ o₂` vs `c₁ ‖ o₂'`) preserves security identically via `frameLeft`! -/
def IndProof.frameLeft {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IIdx WIdx : Type} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {q : ENat}
    {o₂ o₂' : OracleImpl O₂}
    (c₁ : ComputableOracleImpl Op O₁)
    (p : IndProof evalOp IndAs WinAs q o₂ o₂') :
    IndProof evalOp IndAs WinAs q
      (parOracle (c₁.toOracleImpl evalOp) o₂)
      (parOracle (c₁.toOracleImpl evalOp) o₂') :=
  IndProof.trans ((OracleReduction.frameLeft c₁ O₂).apply evalOp o₂) q
    (IndProof.ofObsEq (ObsClose.symm (OracleReduction.frameLeft_apply_obsEq evalOp c₁ o₂)))
    (IndProof.trans ((OracleReduction.frameLeft c₁ O₂).apply evalOp o₂') q
      (IndProof.reduction (OracleReduction.frameLeft c₁ O₂) q q
        (OracleReduction.frameLeft_queryBound c₁ O₂ q) p)
      (IndProof.ofObsEq (OracleReduction.frameLeft_apply_obsEq evalOp c₁ o₂')))

/-- **SSProve Parallel Composition Rule on `IndProof`**:
if `c₁ ≈ c₁'` and `c₂ ≈ c₂'` (over a shared assumption suite), then `(c₁ ‖ c₂) ≈ (c₁' ‖ c₂')`
via the 2-step state-separating hybrid `c₁ ‖ c₂ ⟹ c₁' ‖ c₂ ⟹ c₁' ‖ c₂'`! -/
def IndProof.par {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IIdx WIdx : Type} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {q : ENat}
    {c₁ c₁' : ComputableOracleImpl Op O₁} {c₂ c₂' : ComputableOracleImpl Op O₂}
    (p₁ : IndProof evalOp IndAs WinAs q (c₁.toOracleImpl evalOp) (c₁'.toOracleImpl evalOp))
    (p₂ : IndProof evalOp IndAs WinAs q (c₂.toOracleImpl evalOp) (c₂'.toOracleImpl evalOp)) :
    IndProof evalOp IndAs WinAs q
      (parOracle (c₁.toOracleImpl evalOp) (c₂.toOracleImpl evalOp))
      (parOracle (c₁'.toOracleImpl evalOp) (c₂'.toOracleImpl evalOp)) :=
  IndProof.trans (parOracle (c₁'.toOracleImpl evalOp) (c₂.toOracleImpl evalOp)) q
    (p₁.frameRight c₂)
    (p₂.frameLeft c₁')

/-! ## 6. Maurer's Constructive Cryptography Wrapper (`Constructs`) & Composition Laws -/

/-- **Maurer's Constructive Cryptography Construction Certificate (`Constructs`)**:
certifies that an explicit, executable protocol converter `protocol : OracleReduction Op O_R O_S`
constructs an ideal resource `ideal : OracleImpl O_Ideal` from an assumed resource
`real : OracleImpl O_R` with an explicit, executable simulator `simulator : OracleReduction Op O_Ideal O_S`,
backed by a full constructive `IndProof` tree proving `protocol ◇ real ≈ simulator ◇ ideal`. -/
structure Constructs {OpI I_R I_Ideal I_S : Type} {Op : OracleSpec OpI}
    {O_R : OracleSpec I_R} {O_Ideal : OracleSpec I_Ideal} {O_S : OracleSpec I_S}
    (evalOp : OpEval Op)
    {IIdx WIdx : Type}
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx)
    (q : ENat)
    (real : OracleImpl O_R) (ideal : OracleImpl O_Ideal) where
  /-- Explicit computable protocol converter `π` attached to `real`. -/
  protocol  : OracleReduction Op O_R O_S
  /-- Explicit computable simulator converter `σ` attached to `ideal`. -/
  simulator : OracleReduction Op O_Ideal O_S
  /-- Constructive game-hopping proof that `π ◇ real ≈ σ ◇ ideal` under `(IndAs, WinAs)`. -/
  security  : IndProof evalOp IndAs WinAs q (protocol.apply evalOp real) (simulator.apply evalOp ideal)

/-- **Maurer CC Right-Framing Theorem (`Constructs.frameRight`)**:
lifts any construction `R ──(π, σ)──► S` to `(R ‖ C) ──(π ‖ id, σ ‖ id)──► (S ‖ C)` for any
computable sibling resource `C`! -/
def Constructs.frameRight {OpI I_R I_Ideal I_S I_C : Type} {Op : OracleSpec OpI}
    {O_R : OracleSpec I_R} {O_Ideal : OracleSpec I_Ideal} {O_S : OracleSpec I_S}
    {O_C : OracleSpec I_C} {evalOp : OpEval Op}
    {IIdx WIdx : Type} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q : ENat} {real : OracleImpl O_R} {ideal : OracleImpl O_Ideal}
    (C : Constructs (O_S := O_S) evalOp IndAs WinAs q real ideal)
    (sibling : ComputableOracleImpl Op O_C) :
    Constructs (O_S := SumSpec O_S O_C) evalOp IndAs WinAs q
      (parOracle real (sibling.toOracleImpl evalOp))
      (parOracle ideal (sibling.toOracleImpl evalOp)) where
  protocol  := C.protocol.parLeft O_C
  simulator := C.simulator.parLeft O_C
  security  :=
    IndProof.trans (parOracle (C.protocol.apply evalOp real) (sibling.toOracleImpl evalOp)) q
      (IndProof.ofObsEq (OracleReduction.parLeft_apply_parOracle_obsEq evalOp C.protocol real (sibling.toOracleImpl evalOp)))
      (IndProof.trans (parOracle (C.simulator.apply evalOp ideal) (sibling.toOracleImpl evalOp)) q
        (C.security.frameRight sibling)
        (IndProof.ofObsEq (ObsClose.symm
          (OracleReduction.parLeft_apply_parOracle_obsEq evalOp C.simulator ideal (sibling.toOracleImpl evalOp)))))

/-- **Maurer CC Left-Framing Theorem (`Constructs.frameLeft`)**:
lifts any construction `R ──(π, σ)──► S` to `(C ‖ R) ──(id ‖ π, id ‖ σ)──► (C ‖ S)` for any
computable sibling resource `C`! -/
def Constructs.frameLeft {OpI I_C I_R I_Ideal I_S : Type} {Op : OracleSpec OpI}
    {O_C : OracleSpec I_C} {O_R : OracleSpec I_R} {O_Ideal : OracleSpec I_Ideal}
    {O_S : OracleSpec I_S} {evalOp : OpEval Op}
    {IIdx WIdx : Type} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q : ENat} {real : OracleImpl O_R} {ideal : OracleImpl O_Ideal}
    (sibling : ComputableOracleImpl Op O_C)
    (C : Constructs (O_S := O_S) evalOp IndAs WinAs q real ideal) :
    Constructs (O_S := SumSpec O_C O_S) evalOp IndAs WinAs q
      (parOracle (sibling.toOracleImpl evalOp) real)
      (parOracle (sibling.toOracleImpl evalOp) ideal) where
  protocol  := OracleReduction.parRight O_C C.protocol
  simulator := OracleReduction.parRight O_C C.simulator
  security  :=
    IndProof.trans (parOracle (sibling.toOracleImpl evalOp) (C.protocol.apply evalOp real)) q
      (IndProof.ofObsEq (OracleReduction.parRight_apply_parOracle_obsEq evalOp (sibling.toOracleImpl evalOp) C.protocol real))
      (IndProof.trans (parOracle (sibling.toOracleImpl evalOp) (C.simulator.apply evalOp ideal)) q
        (C.security.frameLeft sibling)
        (IndProof.ofObsEq (ObsClose.symm
          (OracleReduction.parRight_apply_parOracle_obsEq evalOp (sibling.toOracleImpl evalOp) C.simulator ideal))))

/-- **Maurer CC Sequential Composition Theorem (`Constructs.composeSeq`)**:
stacks two constructions `R ──(π₁, σ₁)──► S` and `S ──(π₂, σ₂)──► T` whenever the upper honest
protocol `π₂` commutes with the lower simulator `σ₁` (`π₂ ◇ (σ₁ ◇ S) ≈ σ₁' ◇ (π₂ ◇ S)`), yielding
a single construction `R ──(π₁.compose π₂, σ₂.compose σ₁')──► T` with explicit composed protocol
and simulator! -/
def Constructs.composeSeq {OpI I_R I_M I_M' I_T I_Out₂ I_Out : Type} {Op : OracleSpec OpI}
    {O_R : OracleSpec I_R} {O_M : OracleSpec I_M} {O_M' : OracleSpec I_M'}
    {O_T : OracleSpec I_T} {O_Out₂ : OracleSpec I_Out₂} {O_Out : OracleSpec I_Out}
    {evalOp : OpEval Op}
    {IIdx WIdx : Type} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_out q_mid q_sim : ENat}
    {R : OracleImpl O_R} {S : OracleImpl O_M} {T : OracleImpl O_T}
    (C₁ : Constructs (O_S := O_M') evalOp IndAs WinAs q_mid R S)
    (C₂ : Constructs (O_S := O_Out₂) evalOp IndAs WinAs q_sim S T)
    (π₂_ext : OracleReduction Op O_M' O_Out)
    (σ₁_lifted : OracleReduction Op O_Out₂ O_Out)
    (hQπ : π₂_ext.QueryBound q_out q_mid)
    (hQσ : σ₁_lifted.QueryBound q_out q_sim)
    (hComm : ObsEq (π₂_ext.apply evalOp (C₁.simulator.apply evalOp S))
                   (σ₁_lifted.apply evalOp (C₂.protocol.apply evalOp S))) :
    Constructs (O_S := O_Out) evalOp IndAs WinAs q_out R T where
  protocol  := C₁.protocol.compose π₂_ext
  simulator := C₂.simulator.compose σ₁_lifted
  security  :=
    -- Hop 1: (π₁ ∘ π₂_ext) ◇ R ≈ π₂_ext ◇ (π₁ ◇ R)
    IndProof.trans (π₂_ext.apply evalOp (C₁.protocol.apply evalOp R)) q_out
      (IndProof.ofObsEq (OracleReduction.compose_apply_obsEq evalOp C₁.protocol π₂_ext R))
    -- Hop 2: π₂_ext ◇ (π₁ ◇ R) ⟹ π₂_ext ◇ (σ₁ ◇ S)  [by C₁.security]
    (IndProof.trans (π₂_ext.apply evalOp (C₁.simulator.apply evalOp S)) q_out
      (IndProof.reduction π₂_ext q_out q_mid hQπ C₁.security)
    -- Hop 3: π₂_ext ◇ (σ₁ ◇ S) ≈ σ₁_lifted ◇ (π₂ ◇ S) [Converter Commutation!]
    (IndProof.trans (σ₁_lifted.apply evalOp (C₂.protocol.apply evalOp S)) q_out
      (IndProof.ofObsEq hComm)
    -- Hop 4: σ₁_lifted ◇ (π₂ ◇ S) ⟹ σ₁_lifted ◇ (σ₂ ◇ T) [by C₂.security]
    (IndProof.trans (σ₁_lifted.apply evalOp (C₂.simulator.apply evalOp T)) q_out
      (IndProof.reduction σ₁_lifted q_out q_sim hQσ C₂.security)
    -- Hop 5: σ₁_lifted ◇ (σ₂ ◇ T) ≈ (σ₂ ∘ σ₁_lifted) ◇ T
    (IndProof.ofObsEq (ObsClose.symm
      (OracleReduction.compose_apply_obsEq evalOp C₂.simulator σ₁_lifted T))))))

end ConstructiveReductions
