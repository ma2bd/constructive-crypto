import ConstructiveReductions.Comp.OracleImpl

/-!
# Computable Oracle Reductions (`OracleReduction`, `OrientedReduction`, `WinReduction`)

Defines 100% computable black-box oracle transformers:
- `OracleReduction Op O₁ O₂`: stateful randomized transformer from inner oracle `O₁` to outer `O₂`.
- `OrientedReduction Op O₁ O₂`: `OracleReduction` with an output-negation bit `flip : Bool` (for `symm`).
- `WinReduction Op O₁ O₂ Out₁ Out₂`: `OracleReduction` with a computable `finalize` stage (generalizing
  both `OrientedReduction` and search/winning-game reductions).

Also defines `apply` (`◇`), `identity`, `compose`, `applyToAdversary`, linear `QueryBound`, and proves
the core dual-action commutation theorem (`goodDoubleAction`) and syntactic composition (`applyToAdversary_compose`).
-/

namespace ConstructiveReductions

/-- A computable stateful randomized oracle reduction transforming an inner oracle `O₁`
into an outer oracle `O₂`, using ambient typed primitive operations `Op`. -/
structure OracleReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂) : Type 1 where
  /-- Local internal state type maintained by the reduction. -/
  stateType    : Type
  /-- Computable setup program producing the initial reduction state (may query `O₁`). -/
  initialState : AdversaryComp Op O₁ stateType
  /-- Computable handler simulating each outer query `q : I₂` using `O₁` and local state. -/
  queries      : (q : I₂) → ReductionComp Op O₁ stateType (O₂ q)

namespace OracleReduction

/-- Directly evaluate a `ReductionComp` into `RandState (S × Sₒ)` using inner oracle `impl`. -/
def evalReduction {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {S Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RandState Sₒ)) :
    ReductionComp Op O₁ S α → S × Sₒ → Dist (α × (S × Sₒ))
  | .pure a, st                => Dist.pure (a, st)
  | .call (.oracle q) k, (sr, so) => (impl q so).bind fun (r, so') => evalReduction evalOp impl (k r) (sr, so')
  | .call (.rand r) k, st      => (RandSpec.toDist r).bind fun x => evalReduction evalOp impl (k x) st
  | .call (.op p) k, st        => evalReduction evalOp impl (k (evalOp p)) st
  | .call .getState k, (sr, so) => evalReduction evalOp impl (k sr) (sr, so)
  | .call (.setState sr') k, (_, so) => evalReduction evalOp impl (k ()) (sr', so)

/-- Directly evaluate an `AdversaryComp` into `RandState Sₒ` using oracle `impl`. -/
def evalAdversaryState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RandState Sₒ)) :
    AdversaryComp Op O₁ α → Sₒ → Dist (α × Sₒ)
  | .pure a, so            => Dist.pure (a, so)
  | .call (.oracle q) k, so => (impl q so).bind fun (r, so') => evalAdversaryState evalOp impl (k r) so'
  | .call (.rand r) k, so  => (RandSpec.toDist r).bind fun x => evalAdversaryState evalOp impl (k x) so
  | .call (.op p) k, so    => evalAdversaryState evalOp impl (k (evalOp p)) so

theorem evalAdversaryState_eq_simulate {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RandState Sₒ))
    (c : AdversaryComp Op O₁ α) (so : Sₒ) :
    evalAdversaryState evalOp impl c so = (Comp.simulate (AdversaryComp.liftImpl evalOp impl) c).run so := by
  induction c generalizing so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      change (impl q₁ so).bind (fun p => evalAdversaryState evalOp impl (k p.1) p.2) =
        (impl q₁ so).bind (fun p => (Comp.simulate (AdversaryComp.liftImpl evalOp impl) (k p.1)).run p.2)
      apply congrArg (Dist.bind (impl q₁ so))
      funext p; exact ih p.1 p.2
    | rand r =>
      change (RandSpec.toDist r).bind (fun x => evalAdversaryState evalOp impl (k x) so) =
        ((RandSpec.toDist r).map (fun x => (x, so))).bind
          (fun p => (Comp.simulate (AdversaryComp.liftImpl evalOp impl) (k p.1)).run p.2)
      rw [Dist.bind_map]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x so
    | op p =>
      exact ih (evalOp p) so

theorem evalAdversaryState_bind {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {Sₒ α β : Type} (impl : Comp.QueryImpl O₁ (RandState Sₒ))
    (c : AdversaryComp Op O₁ α) (f : α → AdversaryComp Op O₁ β) (so : Sₒ) :
    evalAdversaryState evalOp impl (c.bind f) so =
      (evalAdversaryState evalOp impl c so).bind fun p => evalAdversaryState evalOp impl (f p.1) p.2 := by
  induction c generalizing so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [Comp.call_bind, evalAdversaryState, Dist.bind_assoc]
      apply congrArg (Dist.bind (impl q₁ so))
      funext p; exact ih p.1 p.2
    | rand r =>
      simp only [Comp.call_bind, evalAdversaryState, Dist.bind_assoc]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x so
    | op p =>
      exact ih (evalOp p) so

/-- Apply an `OracleReduction` to an underlying semantic `OracleImpl O₁` to obtain an `OracleImpl O₂`. -/
def apply {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁) : OracleImpl O₂ where
  stateType := r.stateType × o.stateType
  initialState :=
    o.initialState.bind fun so => evalAdversaryState evalOp o.queries r.initialState so
  queries q := evalReduction evalOp o.queries (r.queries q)

/-- Identity oracle reduction. -/
def identity {OpI I : Type} (Op : OracleSpec OpI) (O : OracleSpec I) : OracleReduction Op O O where
  stateType := Unit
  initialState := Comp.pure ()
  queries q := ReductionComp.query q

/-- Build a stateless `OracleReduction` (state type `Unit`, pure initial state). -/
def stateless {OpI I₁ I₂ : Type} (Op : OracleSpec OpI)
    (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂)
    (queries : (q : I₂) → ReductionComp Op O₁ Unit (O₂ q)) : OracleReduction Op O₁ O₂ where
  stateType := Unit
  initialState := Comp.pure ()
  queries := queries

/-- Lower a stateful `ReductionComp Op O₁ S α` into `S → AdversaryComp Op O₁ (α × S)` by threading `S`. -/
def lowerState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {S α : Type} :
    ReductionComp Op O₁ S α → S → AdversaryComp Op O₁ (α × S)
  | .pure a, s               => .pure (a, s)
  | .call (.oracle q) k, s   => .call (.oracle q) (fun r => lowerState (k r) s)
  | .call (.rand r) k, s     => .call (.rand r) (fun x => lowerState (k x) s)
  | .call (.op p) k, s       => .call (.op p) (fun y => lowerState (k y) s)
  | .call .getState k, s     => lowerState (k s) s
  | .call (.setState s') k, _ => lowerState (k ()) s'

theorem lowerState_bind {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {S α β : Type}
    (c : ReductionComp Op O₁ S α) (f : α → ReductionComp Op O₁ S β) (s : S) :
    lowerState (c.bind f) s = (lowerState c s).bind (fun p => lowerState (f p.1) p.2) := by
  induction c generalizing s with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ => simp only [Comp.call_bind, lowerState]; congr 1; funext r; exact ih r s
    | rand r    => simp only [Comp.call_bind, lowerState]; congr 1; funext x; exact ih x s
    | op p      => simp only [Comp.call_bind, lowerState]; congr 1; funext y; exact ih y s
    | getState  => exact ih s s
    | setState s' => exact ih () s'

/-- Lift an outer `AdversaryComp Op O₂ Out` through `r.queries` into `ReductionComp Op O₁ r.stateType Out`. -/
def liftAdversary {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {Out : Type} (r : OracleReduction Op O₁ O₂) :
    AdversaryComp Op O₂ Out → ReductionComp Op O₁ r.stateType Out
  | .pure a            => .pure a
  | .call (.oracle q) k => (r.queries q).bind (fun resp => r.liftAdversary (k resp))
  | .call (.rand rd) k => .call (.rand rd) (fun x => r.liftAdversary (k x))
  | .call (.op p) k    => .call (.op p) (fun y => r.liftAdversary (k y))

theorem liftAdversary_bind {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {α β : Type} (r : OracleReduction Op O₁ O₂) (c : AdversaryComp Op O₂ α) (f : α → AdversaryComp Op O₂ β) :
    r.liftAdversary (c.bind f) = (r.liftAdversary c).bind (fun a => r.liftAdversary (f a)) := by
  induction c with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₂ =>
      simp only [Comp.call_bind, liftAdversary, Comp.bind_assoc]
      congr 1; funext resp; exact ih resp
    | rand rd => simp only [Comp.call_bind, liftAdversary]; congr 1; funext x; exact ih x
    | op p    => simp only [Comp.call_bind, liftAdversary]; congr 1; funext y; exact ih y

/-- Apply `r` to an adversary `A`, returning both `A`'s output and `r`'s final local state. -/
def applyToAdversaryWithState {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (r : OracleReduction Op O₁ O₂) (A : AdversaryComp Op O₂ Out) :
    AdversaryComp Op O₁ (Out × r.stateType) :=
  r.initialState.bind fun sr => lowerState (r.liftAdversary A) sr

/-- Apply `r` to an adversary `A`, discarding `r`'s local state. -/
def applyToAdversary {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (r : OracleReduction Op O₁ O₂) (A : AdversaryComp Op O₂ Out) :
    AdversaryComp Op O₁ Out :=
  (r.applyToAdversaryWithState A).map Prod.fst

/-- Lift a `ReductionComp` over state `S₁` into state `S₂` using an embedding `embed : S₁ → S₂`
and a total projection `proj : S₂ → S₁` (with `proj (embed s) = s`).
Uses **zero `Classical.choice`**. -/
def mapState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₁ S₂ α : Type} (embed : S₁ → S₂) (proj : S₂ → S₁) :
    ReductionComp Op O₁ S₁ α → ReductionComp Op O₁ S₂ α
  | .pure a            => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => mapState embed proj (k r))
  | .call (.rand r) k  => .call (.rand r) (fun x => mapState embed proj (k x))
  | .call (.op p) k    => .call (.op p) (fun y => mapState embed proj (k y))
  | .call .getState k  => .call .getState (fun s₂ => mapState embed proj (k (proj s₂)))
  | .call (.setState s) k => .call (.setState (embed s)) (fun _ => mapState embed proj (k ()))

/-- Lift `c₁ : ReductionComp Op O₁ S₁ α` into the right component of `S₂ × S₁`, preserving `S₂`. -/
def liftStateRight {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₂ S₁ α : Type} : ReductionComp Op O₁ S₁ α → ReductionComp Op O₁ (S₂ × S₁) α
  | .pure a            => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => liftStateRight (k r))
  | .call (.rand r) k  => .call (.rand r) (fun x => liftStateRight (k x))
  | .call (.op p) k    => .call (.op p) (fun y => liftStateRight (k y))
  | .call .getState k  => .call .getState (fun st => liftStateRight (k st.2))
  | .call (.setState s₁) k =>
      .call .getState (fun st => .call (.setState (st.1, s₁)) (fun _ => liftStateRight (k ())))

/-- Lower `ReductionComp Op O₂ S₂ α` through `r₁ : OracleReduction Op O₁ O₂` into
`ReductionComp Op O₁ (S₂ × r₁.stateType) α`. -/
def liftReductionThrough {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S₂ α : Type}
    (r₁ : OracleReduction Op O₁ O₂) :
    ReductionComp Op O₂ S₂ α → ReductionComp Op O₁ (S₂ × r₁.stateType) α
  | .pure a            => .pure a
  | .call (.oracle q) k => (liftStateRight (r₁.queries q)).bind (fun resp => liftReductionThrough r₁ (k resp))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftReductionThrough r₁ (k x))
  | .call (.op p) k    => .call (.op p) (fun y => liftReductionThrough r₁ (k y))
  | .call .getState k  => .call .getState (fun st => liftReductionThrough r₁ (k st.1))
  | .call (.setState s₂) k =>
      .call .getState (fun st => .call (.setState (s₂, st.2)) (fun _ => liftReductionThrough r₁ (k ())))

/-- Sequential composition of oracle reductions: given `r₁ : O₁ → O₂` and `r₂ : O₂ → O₃`,
produce `r₁.compose r₂ : O₁ → O₃`. -/
def compose {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃) :
    OracleReduction Op O₁ O₃ where
  stateType := r₂.stateType × r₁.stateType
  initialState := r₁.applyToAdversaryWithState r₂.initialState
  queries q := liftReductionThrough r₁ (r₂.queries q)

/-! ### Core Semantic Commutation Lemmas (`goodDoubleAction`) -/

/-- Step commutation: evaluating a `ReductionComp` directly into `RandState (S × Sₒ)` produces
the exact same distribution (up to state-pair reassociation) as first lowering `S` via
`lowerState` and then evaluating into `RandState Sₒ`. -/
theorem evalReduction_eq_lowerState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {S Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RandState Sₒ))
    (c : ReductionComp Op O₁ S α) (sr : S) (so : Sₒ) :
    evalReduction evalOp impl c (sr, so) =
    (evalAdversaryState evalOp impl (lowerState c sr) so).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction c generalizing sr so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [evalReduction, lowerState, evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (impl q₁ so))
      funext p; exact ih p.1 sr p.2
    | rand r =>
      simp only [evalReduction, lowerState, evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x sr so
    | op p => exact ih (evalOp p) sr so
    | getState => exact ih sr sr so
    | setState sr' => exact ih () sr' so

/-- Adversary-level commutation: running `A` against `r.apply evalOp o` from `(sr, so)`
equals running `lowerState (r.liftAdversary A) sr` against `o` from `so`. -/
theorem goodDoubleAction_core {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁)
    (A : AdversaryComp Op O₂ Out) (sr : r.stateType) (so : o.stateType) :
    evalAdversaryState evalOp (r.apply evalOp o).queries A (sr, so) =
    (evalAdversaryState evalOp o.queries (lowerState (r.liftAdversary A) sr) so).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction A generalizing sr so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₂ =>
      simp only [evalAdversaryState, apply, liftAdversary, lowerState_bind, evalAdversaryState_bind, Dist.map_bind]
      rw [evalReduction_eq_lowerState evalOp o.queries (r.queries q₂) sr so, Dist.bind_map]
      apply congrArg (Dist.bind _)
      funext p
      exact ih p.1.1 p.1.2 p.2
    | rand rd =>
      simp only [evalAdversaryState, liftAdversary, lowerState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x sr so
    | op p => exact ih (evalOp p) sr so

/-- **Dual Action Commutation (`goodDoubleAction_withState`)**:
running `A` against `r.apply evalOp o` yields the exact same joint distribution over
`(out, (sr, so))` as running `r.applyToAdversaryWithState A` against `o`. -/
theorem goodDoubleAction_withState {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁)
    (A : AdversaryComp Op O₂ Out) :
    AdversaryComp.runWithState evalOp A (r.apply evalOp o) =
    (AdversaryComp.runWithState evalOp (r.applyToAdversaryWithState A) o).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  simp only [AdversaryComp.runWithState, ← evalAdversaryState_eq_simulate, applyToAdversaryWithState,
    evalAdversaryState_bind, Dist.map_bind]
  change (o.initialState.bind fun so => evalAdversaryState evalOp o.queries r.initialState so).bind
      (fun p => evalAdversaryState evalOp (r.apply evalOp o).queries A p) = _
  rw [Dist.bind_assoc]
  apply congrArg (Dist.bind o.initialState)
  funext so
  apply congrArg (Dist.bind _)
  funext ⟨sr, so'⟩
  exact goodDoubleAction_core evalOp r o A sr so'

/-- **Dual Action Commutation (`goodDoubleAction`)**:
`run A (r ◇ o) = run (r.applyToAdversary A) o`. -/
theorem goodDoubleAction {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁)
    (A : AdversaryComp Op O₂ Out) :
    AdversaryComp.run evalOp A (r.apply evalOp o) =
    AdversaryComp.run evalOp (r.applyToAdversary A) o := by
  unfold AdversaryComp.run
  rw [goodDoubleAction_withState]
  simp only [AdversaryComp.runWithState, applyToAdversary, ← evalAdversaryState_eq_simulate,
    Comp.map, evalAdversaryState_bind, Dist.map_bind]
  rfl

/-- Commutation for `mapState` under `lowerState`. -/
theorem lowerState_mapState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₁ S₂ α : Type} (embed : S₁ → S₂) (proj : S₂ → S₁)
    (hinv : ∀ s, proj (embed s) = s) (c : ReductionComp Op O₁ S₁ α) (s : S₁) :
    lowerState (mapState embed proj c) (embed s) =
    (lowerState c s).map (fun p => (p.1, embed p.2)) := by
  induction c generalizing s with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ => simp only [mapState, lowerState, Comp.map_call]; congr 1; funext r; exact ih r s
    | rand rd   => simp only [mapState, lowerState, Comp.map_call]; congr 1; funext x; exact ih x s
    | op p      => simp only [mapState, lowerState, Comp.map_call]; congr 1; funext y; exact ih y s
    | getState  => simp only [mapState, lowerState, hinv]; exact ih s s
    | setState s' => exact ih () s'

/-- Identity reduction acts as identity on `AdversaryComp.run`. -/
theorem applyToAdversary_identity_run {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    {Out : Type} (evalOp : OpEval Op) (o : OracleImpl O) (A : AdversaryComp Op O Out) :
    AdversaryComp.run evalOp ((identity Op O).applyToAdversary A) o = AdversaryComp.run evalOp A o := by
  have hcore : ∀ (c : AdversaryComp Op O Out),
      lowerState ((identity Op O).liftAdversary c) () = c.map (fun a => (a, ())) := by
    intro c
    induction c with
    | pure a => rfl
    | call q k ih =>
      cases q with
      | oracle q₁ =>
        change lowerState ((Comp.call (ReductionEffect.oracle q₁) Comp.pure).bind fun resp =>
          (identity Op O).liftAdversary (k resp)) () = _
        rw [Comp.call_bind]
        simp only [lowerState, Comp.map_call]
        congr 1; funext r; exact ih r
      | rand rd => simp only [liftAdversary, lowerState, Comp.map_call]; congr 1; funext x; exact ih x
      | op p    => simp only [liftAdversary, lowerState, Comp.map_call]; congr 1; funext y; exact ih y
  have heq : (identity Op O).applyToAdversary A = A := by
    change (lowerState ((identity Op O).liftAdversary A) ()).map Prod.fst = A
    rw [hcore]
    exact (Comp.map_map Prod.fst (fun a => (a, ())) A).trans (Comp.bind_pure A)
  rw [heq]

/-- Helper: `liftStateRight` commutes with `lowerState`. -/
theorem lowerState_liftStateRight {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₂ S₁ α : Type} (c : ReductionComp Op O₁ S₁ α) (s₂ : S₂) (s₁ : S₁) :
    lowerState (liftStateRight c) (s₂, s₁) =
    (lowerState c s₁).map (fun p => (p.1, (s₂, p.2))) := by
  induction c generalizing s₁ with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ => simp only [liftStateRight, lowerState, Comp.map_call]; congr 1; funext r; exact ih r s₁
    | rand rd   => simp only [liftStateRight, lowerState, Comp.map_call]; congr 1; funext x; exact ih x s₁
    | op p      => simp only [liftStateRight, lowerState, Comp.map_call]; congr 1; funext y; exact ih y s₁
    | getState  => exact ih s₁ s₁
    | setState s₁' => exact ih () s₁'

/-- Helper: `liftReductionThrough r₁` commutes with `lowerState`. -/
theorem lowerState_liftReductionThrough {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S₂ α : Type}
    (r₁ : OracleReduction Op O₁ O₂) (c : ReductionComp Op O₂ S₂ α) (s₂ : S₂) (s₁ : r₁.stateType) :
    lowerState (liftReductionThrough r₁ c) (s₂, s₁) =
    (lowerState (r₁.liftAdversary (lowerState c s₂)) s₁).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction c generalizing s₂ s₁ with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₂ =>
      simp only [liftReductionThrough, lowerState_bind, lowerState, liftAdversary, lowerState_liftStateRight,
        Comp.map, Comp.bind_assoc, Comp.pure_bind]
      congr 1; funext p; exact ih p.1 s₂ p.2
    | rand rd =>
      simp only [liftReductionThrough, lowerState, liftAdversary, Comp.map_call]
      congr 1; funext x; exact ih x s₂ s₁
    | op p =>
      simp only [liftReductionThrough, lowerState, liftAdversary, Comp.map_call]
      congr 1; funext y; exact ih y s₂ s₁
    | getState => exact ih s₂ s₂ s₁
    | setState s₂' => exact ih () s₂' s₁

/-- Core syntactic composition commutation for `r₁.compose r₂`. -/
theorem lowerState_compose_liftAdversary {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃)
    (c : AdversaryComp Op O₃ Out) (s₂ : r₂.stateType) (s₁ : r₁.stateType) :
    lowerState ((r₁.compose r₂).liftAdversary c) (s₂, s₁) =
    (lowerState (r₁.liftAdversary (lowerState (r₂.liftAdversary c) s₂)) s₁).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction c generalizing s₂ s₁ with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₃ =>
      simp only [liftAdversary, compose, lowerState_bind, lowerState_liftReductionThrough,
        liftAdversary_bind, Comp.map, Comp.bind_assoc, Comp.pure_bind]
      congr 1; funext p; exact ih p.1.1 p.1.2 p.2
    | rand rd =>
      simp only [liftAdversary, lowerState, Comp.map_call]
      congr 1; funext x; exact ih x s₂ s₁
    | op p =>
      simp only [liftAdversary, lowerState, Comp.map_call]
      congr 1; funext y; exact ih y s₂ s₁

/-- Syntactic composition law: applying `r₁.compose r₂` to an adversary `A` produces the
exact same computation as applying `r₁` to `r₂.applyToAdversary A`. -/
theorem applyToAdversary_compose {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃)
    (A : AdversaryComp Op O₃ Out) :
    (r₁.compose r₂).applyToAdversary A = r₁.applyToAdversary (r₂.applyToAdversary A) := by
  unfold applyToAdversary applyToAdversaryWithState
  simp only [Comp.map, Comp.bind_assoc, liftAdversary_bind, lowerState_bind,
    liftAdversary, lowerState, Comp.pure_bind]
  change (r₁.initialState.bind fun s₁ => lowerState (r₁.liftAdversary r₂.initialState) s₁).bind
      (fun p => (lowerState ((r₁.compose r₂).liftAdversary A) p).bind fun q => Comp.pure q.1) = _
  rw [Comp.bind_assoc]
  congr 1; funext s₁
  apply congrArg (Comp.bind (lowerState (r₁.liftAdversary r₂.initialState) s₁))
  funext ⟨s₂, s₁'⟩
  rw [lowerState_compose_liftAdversary r₁ r₂ A s₂ s₁']
  exact Comp.bind_assoc (lowerState (r₁.liftAdversary (lowerState (r₂.liftAdversary A) s₂)) s₁')
    (fun a => Comp.pure (a.1.1, (a.1.2, a.2))) (fun q => Comp.pure q.1)

/-- Query bound specification for an `OracleReduction`: any outer adversary making at most
`q_out` queries is transformed into an inner adversary making at most `q_in` queries. -/
def QueryBound {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q_out q_in : ENat) : Prop :=
  ∀ {Out : Type} (A : AdversaryComp Op O₂ Out), AdversaryQueryLe q_out A → AdversaryQueryLe q_in (r.applyToAdversary A)

/-- Every reduction trivially satisfies `QueryBound r q .top`. -/
theorem QueryBound.toTop {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q : ENat) : QueryBound r q .top :=
  fun A _ => Comp.QueryLe.top AdversaryEffect.isOracle (r.applyToAdversary A)

/-- Helper: `lowerState` preserves inner oracle query counts. -/
theorem queryLe_lowerState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S α : Type} {q : ENat} {c : ReductionComp Op O₁ S α} (s : S)
    (hc : Comp.QueryLe ReductionEffect.isOracle q c) :
    AdversaryQueryLe q (lowerState c s) := by
  induction hc generalizing s with
  | pure a => exact .pure (a, s)
  | callCount i k hi _ ih =>
    cases i with
    | oracle q₁ => exact .callCount (.oracle q₁) _ rfl (fun r => ih r s)
    | _ => cases hi
  | callFree i k hi _ ih =>
    cases i with
    | oracle _ => cases hi
    | rand rd => exact .callFree (.rand rd) _ rfl (fun x => ih x s)
    | op p => exact .callFree (.op p) _ rfl (fun y => ih y s)
    | getState => exact ih s s
    | setState s' => exact ih () s'
  | mono _ hle ih => exact .mono (ih s) hle

/-- Standard linear query bound: if `r.initialState` makes at most `q_init` inner queries
and each `r.queries q₂` makes at most `k` inner queries, then
`QueryBound r (ofNat q) (ofNat (q_init + q * k))`. -/
theorem QueryBound.linear {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q_init k : Nat)
    (hinit : AdversaryQueryLe q_init r.initialState)
    (hstep : ∀ q₂, Comp.QueryLe ReductionEffect.isOracle k (r.queries q₂))
    (q : Nat) :
    QueryBound r (.ofNat q) (.ofNat (q_init + q * k)) := by
  intro Out A hA
  unfold applyToAdversary applyToAdversaryWithState
  apply Comp.QueryLe.map
  have hrun : ∀ (n : Nat) (c : AdversaryComp Op O₂ Out),
      AdversaryQueryLe (.ofNat n) c →
      Comp.QueryLe ReductionEffect.isOracle (.ofNat (n * k)) (r.liftAdversary c) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      induction c with
      | pure a => exact .pure a
      | call i cont ihc =>
        cases i with
        | oracle q₂ => exact False.elim (Comp.QueryLe.no_call_zero rfl hc)
        | rand rd => exact Comp.QueryLe.callFree (ReductionEffect.rand rd) _ rfl (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hc x))
        | op p => exact Comp.QueryLe.callFree (ReductionEffect.op p) _ rfl (fun y => ihc y (Comp.QueryLe.inv_call_false rfl hc y))
    | succ m ihm =>
      intro c hc
      induction c with
      | pure a => exact .pure a
      | call i cont ihc =>
        cases i with
        | oracle q₂ =>
          have hsub := Comp.QueryLe.inv_call_true rfl hc
          have h1 := Comp.QueryLe.bind (hstep q₂) (fun resp => ihm (cont resp) (hsub resp))
          have heq : (ENat.ofNat k) + (ENat.ofNat (m * k)) = ENat.ofNat ((m + 1) * k) := by
            rw [ENat.add_ofNat]
            exact congrArg ENat.ofNat (by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm])
          rw [heq] at h1
          exact h1
        | rand rd => exact Comp.QueryLe.callFree (ReductionEffect.rand rd) _ rfl (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hc x))
        | op p => exact Comp.QueryLe.callFree (ReductionEffect.op p) _ rfl (fun y => ihc y (Comp.QueryLe.inv_call_false rfl hc y))
  have h1 := Comp.QueryLe.bind hinit (fun sr => queryLe_lowerState sr (hrun q A hA))
  simpa using h1

end OracleReduction

/-- An oriented indistinguishability reduction: wraps `red` with a `flip : Bool` bit that
negates the distinguisher's Boolean output on `symm` hops. -/
structure OrientedReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂) : Type 1 where
  /-- Underlying stateful oracle reduction. -/
  red  : OracleReduction Op O₁ O₂
  /-- When `true`, negates the distinguisher's final `Bool` output (for `symm` hops). -/
  flip : Bool := false

namespace OrientedReduction

/-- Flip the orientation bit of an `OrientedReduction`. -/
def negate {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) : OrientedReduction Op O₁ O₂ :=
  { r with flip := !r.flip }

/-- Apply an oriented reduction to a Boolean distinguisher `D`. -/
def applyToAdversary {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) (D : AdversaryComp Op O₂ Bool) : AdversaryComp Op O₁ Bool :=
  (r.red.applyToAdversary D).map (fun b => if r.flip then !b else b)

/-- Identity oriented reduction (no flip). -/
def identity {OpI I : Type} (Op : OracleSpec OpI) (O : OracleSpec I) : OrientedReduction Op O O :=
  { red := OracleReduction.identity Op O, flip := false }

/-- Compose an inner oriented reduction with an outer `OracleReduction`. -/
def composeOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (inner : OrientedReduction Op O₁ O₂) (outer : OracleReduction Op O₂ O₃) :
    OrientedReduction Op O₁ O₃ :=
  { red := inner.red.compose outer, flip := inner.flip }

theorem applyToAdversary_composeOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (inner : OrientedReduction Op O₁ O₂) (outer : OracleReduction Op O₂ O₃)
    (D : AdversaryComp Op O₃ Bool) :
    (inner.composeOuter outer).applyToAdversary D = inner.applyToAdversary (outer.applyToAdversary D) := by
  simp only [applyToAdversary, composeOuter, OracleReduction.applyToAdversary_compose]
  rfl

end OrientedReduction

/-- A general computable reduction with post-processing (`finalize`), unifying both
search/winning-game reductions and combined indistinguishability reductions. -/
structure WinReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂)
    (Out₁ Out₂ : Type) : Type 1 where
  /-- Underlying stateful oracle reduction simulating `O₂` from `O₁`. -/
  red      : OracleReduction Op O₁ O₂
  /-- Post-processor converting the outer output `Out₂` and final reduction state into `Out₁`. -/
  finalize : Out₂ → red.stateType → AdversaryComp Op O₁ Out₁

namespace WinReduction

/-- Apply a `WinReduction` to an adversary `A`. -/
def applyToAdversary {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (r : WinReduction Op O₁ O₂ Out₁ Out₂) (A : AdversaryComp Op O₂ Out₂) :
    AdversaryComp Op O₁ Out₁ :=
  (r.red.applyToAdversaryWithState A).bind fun p => r.finalize p.1 p.2

/-- Promote an `OrientedReduction` to a `WinReduction` over `Bool`. -/
def ofOriented {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) : WinReduction Op O₁ O₂ Bool Bool where
  red := r.red
  finalize b _ := Comp.pure (if r.flip then !b else b)

/-- Compose an inner `WinReduction` with an outer `OracleReduction`. -/
def composeOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ : Type}
    (inner : WinReduction Op O₁ O₂ Out₁ Out₂) (outer : OracleReduction Op O₂ O₃) :
    WinReduction Op O₁ O₃ Out₁ Out₂ where
  red := inner.red.compose outer
  finalize out st := inner.finalize out st.2

/-- Composing a `WinReduction` with an outer `OracleReduction` commutes syntactically
with `applyToAdversary`. -/
theorem applyToAdversary_composeOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ : Type}
    (inner : WinReduction Op O₁ O₂ Out₁ Out₂) (outer : OracleReduction Op O₂ O₃)
    (A : AdversaryComp Op O₃ Out₂) :
    (inner.composeOuter outer).applyToAdversary A = inner.applyToAdversary (outer.applyToAdversary A) := by
  unfold applyToAdversary composeOuter OracleReduction.applyToAdversary OracleReduction.applyToAdversaryWithState
  simp only [Comp.map, Comp.bind_assoc, OracleReduction.liftAdversary_bind,
    OracleReduction.lowerState_bind, OracleReduction.liftAdversary, OracleReduction.lowerState,
    Comp.pure_bind]
  change (inner.red.initialState.bind fun s₁ => OracleReduction.lowerState (inner.red.liftAdversary outer.initialState) s₁).bind
      (fun p => (OracleReduction.lowerState ((inner.red.compose outer).liftAdversary A) p).bind fun q =>
        inner.finalize q.1 q.2.2) = _
  rw [Comp.bind_assoc]
  congr 1; funext s₁
  apply congrArg (Comp.bind (OracleReduction.lowerState (inner.red.liftAdversary outer.initialState) s₁))
  funext ⟨s₂, s₁'⟩
  rw [OracleReduction.lowerState_compose_liftAdversary inner.red outer A s₂ s₁']
  exact Comp.bind_assoc
    (OracleReduction.lowerState (inner.red.liftAdversary (OracleReduction.lowerState (outer.liftAdversary A) s₂)) s₁')
    (fun a => Comp.pure (a.1.1, (a.1.2, a.2))) (fun q => inner.finalize q.1 q.2.2)

end WinReduction

end ConstructiveReductions
