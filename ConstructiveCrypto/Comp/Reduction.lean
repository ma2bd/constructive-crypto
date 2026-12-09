import ConstructiveCrypto.Comp.OracleImpl

/-!
# Computable Oracle Reductions (`OracleReduction`, `OrientedReduction`, `WinReduction`)

Defines 100% computable black-box oracle transformers:
- `OracleReduction Op O₁ O₂`: stateful randomized transformer from inner oracle `O₁` to outer `O₂`.
- `OrientedReduction Op O₁ O₂`: `OracleReduction` with an output-negation bit `flip : Bool` (for `symm`).
- `WinReduction Op O₁ O₂ Out₁ Out₂`: `OracleReduction` with a computable `finalize` stage (generalizing
  both `OrientedReduction` and search/winning-game reductions).

Also defines `apply` (`◇`), `identity`, `comp`, `applyToAdv`, linear `QueryBound`, and proves
the core dual-action commutation theorem (`goodDoubleAction`) and syntactic composition (`applyToAdv_comp`).
-/

namespace ConstructiveCrypto

/-- A computable stateful randomized oracle reduction transforming an inner oracle `O₁`
into an outer oracle `O₂`, using ambient typed primitive operations `Op`. -/
structure OracleReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂) : Type 1 where
  /-- Local internal state type maintained by the reduction. -/
  stateType    : Type
  /-- Computable setup program producing the initial reduction state (may query `O₁`). -/
  initialState : AdvComp Op O₁ stateType
  /-- Computable handler simulating each outer query `q : I₂` using `O₁` and local state. -/
  queries      : (q : I₂) → RedComp Op O₁ stateType (O₂ q)

namespace OracleReduction

/-- Directly evaluate a `RedComp` into `RState (S × Sₒ)` using inner oracle `impl`. -/
def evalRed {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {S Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RState Sₒ)) :
    RedComp Op O₁ S α → S × Sₒ → Dist (α × (S × Sₒ))
  | .pure a, st                => Dist.pure (a, st)
  | .call (.oracle q) k, (sr, so) => (impl q so).bind fun (r, so') => evalRed evalOp impl (k r) (sr, so')
  | .call (.rand r) k, st      => (RandSpec.toDist r).bind fun x => evalRed evalOp impl (k x) st
  | .call (.op p) k, st        => evalRed evalOp impl (k (evalOp p)) st
  | .call .getState k, (sr, so) => evalRed evalOp impl (k sr) (sr, so)
  | .call (.setState sr') k, (_, so) => evalRed evalOp impl (k ()) (sr', so)

/-- Directly evaluate an `AdvComp` into `RState Sₒ` using oracle `impl`. -/
def evalAdvState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RState Sₒ)) :
    AdvComp Op O₁ α → Sₒ → Dist (α × Sₒ)
  | .pure a, so            => Dist.pure (a, so)
  | .call (.oracle q) k, so => (impl q so).bind fun (r, so') => evalAdvState evalOp impl (k r) so'
  | .call (.rand r) k, so  => (RandSpec.toDist r).bind fun x => evalAdvState evalOp impl (k x) so
  | .call (.op p) k, so    => evalAdvState evalOp impl (k (evalOp p)) so

theorem evalAdvState_eq_simulate {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RState Sₒ))
    (c : AdvComp Op O₁ α) (so : Sₒ) :
    evalAdvState evalOp impl c so = (Comp.simulate (AdvComp.liftImpl evalOp impl) c).run so := by
  induction c generalizing so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      change (impl q₁ so).bind (fun p => evalAdvState evalOp impl (k p.1) p.2) =
        (impl q₁ so).bind (fun p => (Comp.simulate (AdvComp.liftImpl evalOp impl) (k p.1)).run p.2)
      apply congrArg (Dist.bind (impl q₁ so))
      funext p; exact ih p.1 p.2
    | rand r =>
      change (RandSpec.toDist r).bind (fun x => evalAdvState evalOp impl (k x) so) =
        ((RandSpec.toDist r).map (fun x => (x, so))).bind
          (fun p => (Comp.simulate (AdvComp.liftImpl evalOp impl) (k p.1)).run p.2)
      rw [Dist.bind_map]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x so
    | op p =>
      exact ih (evalOp p) so

theorem evalAdvState_bind {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {Sₒ α β : Type} (impl : Comp.QueryImpl O₁ (RState Sₒ))
    (c : AdvComp Op O₁ α) (f : α → AdvComp Op O₁ β) (so : Sₒ) :
    evalAdvState evalOp impl (c.bind f) so =
      (evalAdvState evalOp impl c so).bind fun p => evalAdvState evalOp impl (f p.1) p.2 := by
  induction c generalizing so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [Comp.call_bind, evalAdvState, Dist.bind_assoc]
      apply congrArg (Dist.bind (impl q₁ so))
      funext p; exact ih p.1 p.2
    | rand r =>
      simp only [Comp.call_bind, evalAdvState, Dist.bind_assoc]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x so
    | op p =>
      exact ih (evalOp p) so

/-- Apply an `OracleReduction` to an underlying semantic `OracleImpl O₁` to obtain an `OracleImpl O₂`. -/
def apply {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁) : OracleImpl O₂ where
  stateType := r.stateType × o.stateType
  initialState :=
    o.initialState.bind fun so => evalAdvState evalOp o.queries r.initialState so
  queries q := evalRed evalOp o.queries (r.queries q)

/-- Identity oracle reduction. -/
def identity {OpI I : Type} (Op : OracleSpec OpI) (O : OracleSpec I) : OracleReduction Op O O where
  stateType := Unit
  initialState := Comp.pure ()
  queries q := RedComp.query q

/-- Lower a stateful `RedComp Op O₁ S α` into `S → AdvComp Op O₁ (α × S)` by threading `S`. -/
def lowerState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {S α : Type} :
    RedComp Op O₁ S α → S → AdvComp Op O₁ (α × S)
  | .pure a, s               => .pure (a, s)
  | .call (.oracle q) k, s   => .call (.oracle q) (fun r => lowerState (k r) s)
  | .call (.rand r) k, s     => .call (.rand r) (fun x => lowerState (k x) s)
  | .call (.op p) k, s       => .call (.op p) (fun y => lowerState (k y) s)
  | .call .getState k, s     => lowerState (k s) s
  | .call (.setState s') k, _ => lowerState (k ()) s'

theorem lowerState_bind {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {S α β : Type}
    (c : RedComp Op O₁ S α) (f : α → RedComp Op O₁ S β) (s : S) :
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

/-- Lift an outer `AdvComp Op O₂ Out` through `r.queries` into `RedComp Op O₁ r.stateType Out`. -/
def liftAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {Out : Type} (r : OracleReduction Op O₁ O₂) :
    AdvComp Op O₂ Out → RedComp Op O₁ r.stateType Out
  | .pure a            => .pure a
  | .call (.oracle q) k => (r.queries q).bind (fun resp => r.liftAdv (k resp))
  | .call (.rand rd) k => .call (.rand rd) (fun x => r.liftAdv (k x))
  | .call (.op p) k    => .call (.op p) (fun y => r.liftAdv (k y))

theorem liftAdv_bind {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {α β : Type} (r : OracleReduction Op O₁ O₂) (c : AdvComp Op O₂ α) (f : α → AdvComp Op O₂ β) :
    r.liftAdv (c.bind f) = (r.liftAdv c).bind (fun a => r.liftAdv (f a)) := by
  induction c with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₂ =>
      simp only [Comp.call_bind, liftAdv, Comp.bind_assoc]
      congr 1; funext resp; exact ih resp
    | rand rd => simp only [Comp.call_bind, liftAdv]; congr 1; funext x; exact ih x
    | op p    => simp only [Comp.call_bind, liftAdv]; congr 1; funext y; exact ih y

/-- Apply `r` to an adversary `A`, returning both `A`'s output and `r`'s final local state. -/
def applyToAdvWithState {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (r : OracleReduction Op O₁ O₂) (A : AdvComp Op O₂ Out) :
    AdvComp Op O₁ (Out × r.stateType) :=
  r.initialState.bind fun sr => lowerState (r.liftAdv A) sr

/-- Apply `r` to an adversary `A`, discarding `r`'s local state. -/
def applyToAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (r : OracleReduction Op O₁ O₂) (A : AdvComp Op O₂ Out) :
    AdvComp Op O₁ Out :=
  (r.applyToAdvWithState A).map Prod.fst

/-- Lift a `RedComp` over state `S₁` into state `S₂` using an embedding `embed : S₁ → S₂`
and a total projection `proj : S₂ → S₁` (with `proj (embed s) = s`).
Uses **zero `Classical.choice`**. -/
def mapState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₁ S₂ α : Type} (embed : S₁ → S₂) (proj : S₂ → S₁) :
    RedComp Op O₁ S₁ α → RedComp Op O₁ S₂ α
  | .pure a            => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => mapState embed proj (k r))
  | .call (.rand r) k  => .call (.rand r) (fun x => mapState embed proj (k x))
  | .call (.op p) k    => .call (.op p) (fun y => mapState embed proj (k y))
  | .call .getState k  => .call .getState (fun s₂ => mapState embed proj (k (proj s₂)))
  | .call (.setState s) k => .call (.setState (embed s)) (fun _ => mapState embed proj (k ()))

/-- Lift `c₁ : RedComp Op O₁ S₁ α` into the right component of `S₂ × S₁`, preserving `S₂`. -/
def liftStateRight {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₂ S₁ α : Type} : RedComp Op O₁ S₁ α → RedComp Op O₁ (S₂ × S₁) α
  | .pure a            => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => liftStateRight (k r))
  | .call (.rand r) k  => .call (.rand r) (fun x => liftStateRight (k x))
  | .call (.op p) k    => .call (.op p) (fun y => liftStateRight (k y))
  | .call .getState k  => .call .getState (fun st => liftStateRight (k st.2))
  | .call (.setState s₁) k =>
      .call .getState (fun st => .call (.setState (st.1, s₁)) (fun _ => liftStateRight (k ())))

/-- Lower `RedComp Op O₂ S₂ α` through `r₁ : OracleReduction Op O₁ O₂` into
`RedComp Op O₁ (S₂ × r₁.stateType) α`. -/
def liftRedThrough {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S₂ α : Type}
    (r₁ : OracleReduction Op O₁ O₂) :
    RedComp Op O₂ S₂ α → RedComp Op O₁ (S₂ × r₁.stateType) α
  | .pure a            => .pure a
  | .call (.oracle q) k => (liftStateRight (r₁.queries q)).bind (fun resp => liftRedThrough r₁ (k resp))
  | .call (.rand rd) k => .call (.rand rd) (fun x => liftRedThrough r₁ (k x))
  | .call (.op p) k    => .call (.op p) (fun y => liftRedThrough r₁ (k y))
  | .call .getState k  => .call .getState (fun st => liftRedThrough r₁ (k st.1))
  | .call (.setState s₂) k =>
      .call .getState (fun st => .call (.setState (s₂, st.2)) (fun _ => liftRedThrough r₁ (k ())))

/-- Sequential composition of oracle reductions: given `r₁ : O₁ → O₂` and `r₂ : O₂ → O₃`,
produce `r₁.comp r₂ : O₁ → O₃`. -/
def comp {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃) :
    OracleReduction Op O₁ O₃ where
  stateType := r₂.stateType × r₁.stateType
  initialState := r₁.applyToAdvWithState r₂.initialState
  queries q := liftRedThrough r₁ (r₂.queries q)

/-! ### Core Semantic Commutation Lemmas (`goodDoubleAction`) -/

/-- Step commutation: evaluating a `RedComp` directly into `RState (S × Sₒ)` produces
the exact same distribution (up to state-pair reassociation) as first lowering `S` via
`lowerState` and then evaluating into `RState Sₒ`. -/
theorem evalRed_eq_lowerState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    (evalOp : OpEval Op) {S Sₒ α : Type} (impl : Comp.QueryImpl O₁ (RState Sₒ))
    (c : RedComp Op O₁ S α) (sr : S) (so : Sₒ) :
    evalRed evalOp impl c (sr, so) =
    (evalAdvState evalOp impl (lowerState c sr) so).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction c generalizing sr so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [evalRed, lowerState, evalAdvState, Dist.map_bind]
      apply congrArg (Dist.bind (impl q₁ so))
      funext p; exact ih p.1 sr p.2
    | rand r =>
      simp only [evalRed, lowerState, evalAdvState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x; exact ih x sr so
    | op p => exact ih (evalOp p) sr so
    | getState => exact ih sr sr so
    | setState sr' => exact ih () sr' so

/-- Adversary-level commutation: running `A` against `r.apply evalOp o` from `(sr, so)`
equals running `lowerState (r.liftAdv A) sr` against `o` from `so`. -/
theorem goodDoubleAction_core {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁)
    (A : AdvComp Op O₂ Out) (sr : r.stateType) (so : o.stateType) :
    evalAdvState evalOp (r.apply evalOp o).queries A (sr, so) =
    (evalAdvState evalOp o.queries (lowerState (r.liftAdv A) sr) so).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction A generalizing sr so with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₂ =>
      simp only [evalAdvState, apply, liftAdv, lowerState_bind, evalAdvState_bind, Dist.map_bind]
      rw [evalRed_eq_lowerState evalOp o.queries (r.queries q₂) sr so, Dist.bind_map]
      apply congrArg (Dist.bind _)
      funext p
      exact ih p.1.1 p.1.2 p.2
    | rand rd =>
      simp only [evalAdvState, liftAdv, lowerState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x sr so
    | op p => exact ih (evalOp p) sr so

/-- **Dual Action Commutation (`goodDoubleAction_withState`)**:
running `A` against `r.apply evalOp o` yields the exact same joint distribution over
`(out, (sr, so))` as running `r.applyToAdvWithState A` against `o`. -/
theorem goodDoubleAction_withState {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁)
    (A : AdvComp Op O₂ Out) :
    AdvComp.runWithState evalOp A (r.apply evalOp o) =
    (AdvComp.runWithState evalOp (r.applyToAdvWithState A) o).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  simp only [AdvComp.runWithState, ← evalAdvState_eq_simulate, applyToAdvWithState,
    evalAdvState_bind, Dist.map_bind]
  change (o.initialState.bind fun so => evalAdvState evalOp o.queries r.initialState so).bind
      (fun p => evalAdvState evalOp (r.apply evalOp o).queries A p) = _
  rw [Dist.bind_assoc]
  apply congrArg (Dist.bind o.initialState)
  funext so
  apply congrArg (Dist.bind _)
  funext ⟨sr, so'⟩
  exact goodDoubleAction_core evalOp r o A sr so'

/-- **Dual Action Commutation (`goodDoubleAction`)**:
`run A (r ◇ o) = run (r.applyToAdv A) o`. -/
theorem goodDoubleAction {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (r : OracleReduction Op O₁ O₂) (o : OracleImpl O₁)
    (A : AdvComp Op O₂ Out) :
    AdvComp.run evalOp A (r.apply evalOp o) =
    AdvComp.run evalOp (r.applyToAdv A) o := by
  unfold AdvComp.run
  rw [goodDoubleAction_withState]
  simp only [AdvComp.runWithState, applyToAdv, ← evalAdvState_eq_simulate,
    Comp.map, evalAdvState_bind, Dist.map_bind]
  rfl

/-- Commutation for `mapState` under `lowerState`. -/
theorem lowerState_mapState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₁ S₂ α : Type} (embed : S₁ → S₂) (proj : S₂ → S₁)
    (hinv : ∀ s, proj (embed s) = s) (c : RedComp Op O₁ S₁ α) (s : S₁) :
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

/-- Identity reduction acts as identity on `AdvComp.run`. -/
theorem applyToAdv_identity_run {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    {Out : Type} (evalOp : OpEval Op) (o : OracleImpl O) (A : AdvComp Op O Out) :
    AdvComp.run evalOp ((identity Op O).applyToAdv A) o = AdvComp.run evalOp A o := by
  have hcore : ∀ (c : AdvComp Op O Out),
      lowerState ((identity Op O).liftAdv c) () = c.map (fun a => (a, ())) := by
    intro c
    induction c with
    | pure a => rfl
    | call q k ih =>
      cases q with
      | oracle q₁ =>
        change lowerState ((Comp.call (RedI.oracle q₁) Comp.pure).bind fun resp =>
          (identity Op O).liftAdv (k resp)) () = _
        rw [Comp.call_bind]
        simp only [lowerState, Comp.map_call]
        congr 1; funext r; exact ih r
      | rand rd => simp only [liftAdv, lowerState, Comp.map_call]; congr 1; funext x; exact ih x
      | op p    => simp only [liftAdv, lowerState, Comp.map_call]; congr 1; funext y; exact ih y
  have heq : (identity Op O).applyToAdv A = A := by
    change (lowerState ((identity Op O).liftAdv A) ()).map Prod.fst = A
    rw [hcore]
    exact (Comp.map_map Prod.fst (fun a => (a, ())) A).trans (Comp.bind_pure A)
  rw [heq]

/-- Helper: `liftStateRight` commutes with `lowerState`. -/
theorem lowerState_liftStateRight {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S₂ S₁ α : Type} (c : RedComp Op O₁ S₁ α) (s₂ : S₂) (s₁ : S₁) :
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

/-- Helper: `liftRedThrough r₁` commutes with `lowerState`. -/
theorem lowerState_liftRedThrough {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {S₂ α : Type}
    (r₁ : OracleReduction Op O₁ O₂) (c : RedComp Op O₂ S₂ α) (s₂ : S₂) (s₁ : r₁.stateType) :
    lowerState (liftRedThrough r₁ c) (s₂, s₁) =
    (lowerState (r₁.liftAdv (lowerState c s₂)) s₁).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction c generalizing s₂ s₁ with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₂ =>
      simp only [liftRedThrough, lowerState_bind, lowerState, liftAdv, lowerState_liftStateRight,
        Comp.map, Comp.bind_assoc, Comp.pure_bind]
      congr 1; funext p; exact ih p.1 s₂ p.2
    | rand rd =>
      simp only [liftRedThrough, lowerState, liftAdv, Comp.map_call]
      congr 1; funext x; exact ih x s₂ s₁
    | op p =>
      simp only [liftRedThrough, lowerState, liftAdv, Comp.map_call]
      congr 1; funext y; exact ih y s₂ s₁
    | getState => exact ih s₂ s₂ s₁
    | setState s₂' => exact ih () s₂' s₁

/-- Core syntactic composition commutation for `r₁.comp r₂`. -/
theorem lowerState_comp_liftAdv {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃)
    (c : AdvComp Op O₃ Out) (s₂ : r₂.stateType) (s₁ : r₁.stateType) :
    lowerState ((r₁.comp r₂).liftAdv c) (s₂, s₁) =
    (lowerState (r₁.liftAdv (lowerState (r₂.liftAdv c) s₂)) s₁).map
      (fun p => (p.1.1, (p.1.2, p.2))) := by
  induction c generalizing s₂ s₁ with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q₃ =>
      simp only [liftAdv, comp, lowerState_bind, lowerState_liftRedThrough,
        liftAdv_bind, Comp.map, Comp.bind_assoc, Comp.pure_bind]
      congr 1; funext p; exact ih p.1.1 p.1.2 p.2
    | rand rd =>
      simp only [liftAdv, lowerState, Comp.map_call]
      congr 1; funext x; exact ih x s₂ s₁
    | op p =>
      simp only [liftAdv, lowerState, Comp.map_call]
      congr 1; funext y; exact ih y s₂ s₁

/-- Syntactic composition law: applying `r₁.comp r₂` to an adversary `A` produces the
exact same computation as applying `r₁` to `r₂.applyToAdv A`. -/
theorem applyToAdv_comp {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (r₁ : OracleReduction Op O₁ O₂) (r₂ : OracleReduction Op O₂ O₃)
    (A : AdvComp Op O₃ Out) :
    (r₁.comp r₂).applyToAdv A = r₁.applyToAdv (r₂.applyToAdv A) := by
  unfold applyToAdv applyToAdvWithState
  simp only [Comp.map, Comp.bind_assoc, liftAdv_bind, lowerState_bind,
    liftAdv, lowerState, Comp.pure_bind]
  change (r₁.initialState.bind fun s₁ => lowerState (r₁.liftAdv r₂.initialState) s₁).bind
      (fun p => (lowerState ((r₁.comp r₂).liftAdv A) p).bind fun q => Comp.pure q.1) = _
  rw [Comp.bind_assoc]
  congr 1; funext s₁
  apply congrArg (Comp.bind (lowerState (r₁.liftAdv r₂.initialState) s₁))
  funext ⟨s₂, s₁'⟩
  rw [lowerState_comp_liftAdv r₁ r₂ A s₂ s₁']
  exact Comp.bind_assoc (lowerState (r₁.liftAdv (lowerState (r₂.liftAdv A) s₂)) s₁')
    (fun a => Comp.pure (a.1.1, (a.1.2, a.2))) (fun q => Comp.pure q.1)

/-- Query bound specification for an `OracleReduction`: any outer adversary making at most
`q_out` queries is transformed into an inner adversary making at most `q_in` queries. -/
def QueryBound {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q_out q_in : ENat) : Prop :=
  ∀ {Out : Type} (A : AdvComp Op O₂ Out), AdvQueryLe q_out A → AdvQueryLe q_in (r.applyToAdv A)

/-- Every reduction trivially satisfies `QueryBound r q .top`. -/
theorem QueryBound.toTop {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (q : ENat) : QueryBound r q .top :=
  fun A _ => Comp.QueryLe.top AdvI.isOracle (r.applyToAdv A)

/-- Helper: `lowerState` preserves inner oracle query counts. -/
theorem queryLe_lowerState {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
    {S α : Type} {q : ENat} {c : RedComp Op O₁ S α} (s : S)
    (hc : Comp.QueryLe RedI.isOracle q c) :
    AdvQueryLe q (lowerState c s) := by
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
    (hinit : AdvQueryLe q_init r.initialState)
    (hstep : ∀ q₂, Comp.QueryLe RedI.isOracle k (r.queries q₂))
    (q : Nat) :
    QueryBound r (.ofNat q) (.ofNat (q_init + q * k)) := by
  intro Out A hA
  unfold applyToAdv applyToAdvWithState
  apply Comp.QueryLe.map
  have hrun : ∀ (n : Nat) (c : AdvComp Op O₂ Out),
      AdvQueryLe (.ofNat n) c →
      Comp.QueryLe RedI.isOracle (.ofNat (n * k)) (r.liftAdv c) := by
    intro n
    induction n with
    | zero =>
      intro c hc
      induction c with
      | pure a => exact .pure a
      | call i cont ihc =>
        cases i with
        | oracle q₂ => exact False.elim (Comp.QueryLe.no_call_zero rfl hc)
        | rand rd => exact Comp.QueryLe.callFree (RedI.rand rd) _ rfl (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hc x))
        | op p => exact Comp.QueryLe.callFree (RedI.op p) _ rfl (fun y => ihc y (Comp.QueryLe.inv_call_false rfl hc y))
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
        | rand rd => exact Comp.QueryLe.callFree (RedI.rand rd) _ rfl (fun x => ihc x (Comp.QueryLe.inv_call_false rfl hc x))
        | op p => exact Comp.QueryLe.callFree (RedI.op p) _ rfl (fun y => ihc y (Comp.QueryLe.inv_call_false rfl hc y))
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
def applyToAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) (D : AdvComp Op O₂ Bool) : AdvComp Op O₁ Bool :=
  (r.red.applyToAdv D).map (fun b => if r.flip then !b else b)

/-- Identity oriented reduction (no flip). -/
def identity {OpI I : Type} (Op : OracleSpec OpI) (O : OracleSpec I) : OrientedReduction Op O O :=
  { red := OracleReduction.identity Op O, flip := false }

/-- Compose an inner oriented reduction with an outer `OracleReduction`. -/
def compOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (inner : OrientedReduction Op O₁ O₂) (outer : OracleReduction Op O₂ O₃) :
    OrientedReduction Op O₁ O₃ :=
  { red := inner.red.comp outer, flip := inner.flip }

theorem applyToAdv_compOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (inner : OrientedReduction Op O₁ O₂) (outer : OracleReduction Op O₂ O₃)
    (D : AdvComp Op O₃ Bool) :
    (inner.compOuter outer).applyToAdv D = inner.applyToAdv (outer.applyToAdv D) := by
  simp only [applyToAdv, compOuter, OracleReduction.applyToAdv_comp]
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
  finalize : Out₂ → red.stateType → AdvComp Op O₁ Out₁

namespace WinReduction

/-- Apply a `WinReduction` to an adversary `A`. -/
def applyToAdv {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (r : WinReduction Op O₁ O₂ Out₁ Out₂) (A : AdvComp Op O₂ Out₂) :
    AdvComp Op O₁ Out₁ :=
  (r.red.applyToAdvWithState A).bind fun p => r.finalize p.1 p.2

/-- Promote an `OrientedReduction` to a `WinReduction` over `Bool`. -/
def ofOriented {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OrientedReduction Op O₁ O₂) : WinReduction Op O₁ O₂ Bool Bool where
  red := r.red
  finalize b _ := Comp.pure (if r.flip then !b else b)

/-- Compose an inner `WinReduction` with an outer `OracleReduction`. -/
def compOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ : Type}
    (inner : WinReduction Op O₁ O₂ Out₁ Out₂) (outer : OracleReduction Op O₂ O₃) :
    WinReduction Op O₁ O₃ Out₁ Out₂ where
  red := inner.red.comp outer
  finalize out st := inner.finalize out st.2

/-- Composing a `WinReduction` with an outer `OracleReduction` commutes syntactically
with `applyToAdv`. -/
theorem applyToAdv_compOuter {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ : Type}
    (inner : WinReduction Op O₁ O₂ Out₁ Out₂) (outer : OracleReduction Op O₂ O₃)
    (A : AdvComp Op O₃ Out₂) :
    (inner.compOuter outer).applyToAdv A = inner.applyToAdv (outer.applyToAdv A) := by
  unfold applyToAdv compOuter OracleReduction.applyToAdv OracleReduction.applyToAdvWithState
  simp only [Comp.map, Comp.bind_assoc, OracleReduction.liftAdv_bind,
    OracleReduction.lowerState_bind, OracleReduction.liftAdv, OracleReduction.lowerState,
    Comp.pure_bind]
  change (inner.red.initialState.bind fun s₁ => OracleReduction.lowerState (inner.red.liftAdv outer.initialState) s₁).bind
      (fun p => (OracleReduction.lowerState ((inner.red.comp outer).liftAdv A) p).bind fun q =>
        inner.finalize q.1 q.2.2) = _
  rw [Comp.bind_assoc]
  congr 1; funext s₁
  apply congrArg (Comp.bind (OracleReduction.lowerState (inner.red.liftAdv outer.initialState) s₁))
  funext ⟨s₂, s₁'⟩
  rw [OracleReduction.lowerState_comp_liftAdv inner.red outer A s₂ s₁']
  exact Comp.bind_assoc
    (OracleReduction.lowerState (inner.red.liftAdv (OracleReduction.lowerState (outer.liftAdv A) s₂)) s₁')
    (fun a => Comp.pure (a.1.1, (a.1.2, a.2))) (fun q => inner.finalize q.1 q.2.2)

end WinReduction

end ConstructiveCrypto
