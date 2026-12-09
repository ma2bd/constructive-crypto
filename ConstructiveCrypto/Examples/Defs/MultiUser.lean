import ConstructiveCrypto.Calculus.Soundness
import ConstructiveCrypto.Cost.ConstructivityB4
import ConstructiveCrypto.Tactic.GameHopping

/-!
# Multi-User Oracle Combinator & Generic Hybrid Reduction (`ConstructiveCrypto.Examples.Defs.MultiUser`)

Lifts any single-user oracle `OracleImpl O` (and any single-user indistinguishability game
`IndGame O`) to `u` independent users sharing the indexed interface
`MultiUserSpec u O : OracleSpec (Fin u × I)` where query `(j, q)` talks to user `j`'s
independent state instance!

Key definitions and theorems:
- `MultiUserSpec u O`: `u`-user oracle specification over `Fin u × I`.
- `distFinProd u ds`: independent product distribution on `Fin u → α` (zero Mathlib).
- `multiUserOracle u o` / `multiUserGame u G`: `u`-user independent product oracle and game.
- `ComputableOracleImpl Op O`: executable oracle implementation whose initialization and step
  transitions are `Comp` programs, so a constructive reduction can simulate arbitrary sibling
  users without `Classical.choice`.
- `multiUserHybridStepRed u i cL cR`: explicit computable reduction embedding a single-user
  challenge into user `i`, simulating users `< i` with `cR` and users `> i` with `cL`.
- `multiUser_hybrid_family u cL cR` & `multiUser_hybrid_red u hu cL cR`: standalone
  **zero-`Classical.choice`** multi-user-to-single-user hybrid reduction (weight `u`).
- `multiUser_hybrid_proof` & `singleUser_to_multiUser_security`: proves for ANY computable
  indistinguishability game `(cL, cR)` and `u > 0`,
  `adv(D, MultiUser u (cL, cR)) ≤ u * adv(R_mu(D), (cL, cR))` for unbounded adversaries!
-/

namespace ConstructiveCrypto.Examples

/-! ## 1. Multi-User Oracle Specification & Product Distribution -/

/-- `u`-user oracle specification: query `(j, q)` invokes query `q` on user `j : Fin u`. -/
abbrev MultiUserSpec {I : Type} (u : Nat) (O : OracleSpec I) : OracleSpec (Fin u × I) :=
  fun p => O p.2

/-- Independent finite-product distribution over `Fin u`: draws each coordinate `j : Fin u`
independently from `ds j`. -/
def distFinProd {α : Type} : (u : Nat) → (Fin u → Dist α) → Dist (Fin u → α)
  | 0, _ => Dist.pure (fun i => Fin.elim0 i)
  | u + 1, ds =>
    (ds 0).bind fun x0 =>
    (distFinProd u (fun j => ds j.succ)).map fun rest =>
      Fin.cases x0 rest

/-- Mapping a coordinatewise function over `distFinProd` equals `distFinProd` of mapped draws. -/
private theorem distFinProd_map {α β : Type} (u : Nat) (ds : Fin u → Dist α) (f : Fin u → α → β) :
    (distFinProd u ds).map (fun st j => f j (st j)) =
    distFinProd u (fun j => (ds j).map (f j)) := by
  induction u with
  | zero =>
    simp only [distFinProd, Dist.map_pure]
    congr 1; funext i; exact Fin.elim0 i
  | succ u ih =>
    simp only [distFinProd, Dist.map_bind, Dist.map_map, Dist.bind_map]
    apply congrArg (Dist.bind (ds 0))
    funext x0
    have hstep : Dist.map (fun rest : Fin u → α => fun j : Fin (u + 1) => f j (Fin.cases x0 rest j))
        (distFinProd u (fun j => ds j.succ)) =
        Dist.map (fun rest' : Fin u → β => Fin.cases (f 0 x0) rest')
          (Dist.map (fun rest : Fin u → α => fun k : Fin u => f k.succ (rest k))
            (distFinProd u (fun j => ds j.succ))) := by
      rw [Dist.map_map]
      congr 1; funext rest j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k; rfl
    rw [hstep, ih (fun k => ds k.succ) (fun k => f k.succ)]

/-- Helper: inserting an independently sampled coordinate `x ← d_i` at index `i : Fin u` into
a `distFinProd` with `none` at `i` and `some ·` elsewhere yields `distFinProd` with `d_i` at `i`. -/
private theorem distFinProd_insert_at {α : Type} :
    ∀ (u : Nat) (i : Fin u) (d_i : Dist α) (ds : Fin u → Dist α),
      (distFinProd u (fun j => if j = i then Dist.pure none else (ds j).map some)).bind
        (fun f => d_i.map (fun x j => if j = i then x else (f j).getD x)) =
      distFinProd u (fun j => if j = i then d_i else ds j)
  | 0, i, _, _ => Fin.elim0 i
  | u + 1, i, d_i, ds => by
    refine Fin.cases (motive := fun i =>
      (distFinProd (u + 1) (fun j => if j = i then Dist.pure none else (ds j).map some)).bind
        (fun f => d_i.map (fun x j => if j = i then x else (f j).getD x)) =
      distFinProd (u + 1) (fun j => if j = i then d_i else ds j)) ?_ ?_ i
    · -- i = 0
      simp only [distFinProd, ↓reduceIte, Dist.pure_bind, Dist.bind_map]
      have hne : ∀ k : Fin u, (k.succ = (0 : Fin (u + 1))) = False :=
        fun k => propext ⟨fun h => Fin.succ_ne_zero k h, False.elim⟩
      have hL : (fun k : Fin u => if k.succ = (0 : Fin (u + 1)) then Dist.pure (none : Option α) else (ds k.succ).map some) =
          fun k => (ds k.succ).map some := by
        funext k; simp [hne k]
      have hR : (fun k : Fin u => if k.succ = (0 : Fin (u + 1)) then d_i else ds k.succ) =
          fun k => ds k.succ := by
        funext k; simp [hne k]
      rw [hL, hR]
      rw [← distFinProd_map u (fun k => ds k.succ) (fun _ x => some x)]
      simp only [Dist.map, Dist.bind_assoc, Dist.pure_bind]
      rw [Dist.bind_comm]
      apply congrArg (Dist.bind d_i)
      funext x
      apply congrArg (Dist.bind (distFinProd u (fun k => ds k.succ)))
      funext rest
      congr 1; funext j
      refine Fin.cases ?_ ?_ j
      · rfl
      · intro k; simp [hne k]
    · -- i = i'.succ
      intro i'
      have h0ne : ((0 : Fin (u + 1)) = i'.succ) = False :=
        propext ⟨fun h => Fin.succ_ne_zero i' h.symm, False.elim⟩
      simp only [distFinProd, h0ne, ↓reduceIte, Dist.bind_map, Dist.bind_assoc]
      apply congrArg (Dist.bind (ds 0))
      funext x0
      have hsucc : ∀ k : Fin u, (k.succ = i'.succ) = (k = i') :=
        fun k => propext ⟨Fin.succ_inj.mp, congrArg Fin.succ⟩
      have hsubL : (fun k : Fin u =>
            if k.succ = i'.succ then Dist.pure (none : Option α) else (ds k.succ).map some) =
          fun k => if k = i' then Dist.pure none else (ds k.succ).map some := by
        funext k; simp [hsucc k]
      have hsubR : (fun k : Fin u => if k.succ = i'.succ then d_i else ds k.succ) =
          fun k => if k = i' then d_i else ds k.succ := by
        funext k; simp [hsucc k]
      rw [hsubL, hsubR]
      have hih := distFinProd_insert_at u i' d_i (fun k => ds k.succ)
      rw [← hih]
      simp only [Dist.map_bind, Dist.map_map]
      apply congrArg (Dist.bind (distFinProd u (fun k => if k = i' then Dist.pure none else (ds k.succ).map some)))
      funext f
      apply congrArg (Dist.map · d_i)
      funext x
      funext j
      refine Fin.cases ?_ ?_ j
      · simp [h0ne]
      · intro k; simp [hsucc k]

/-- `u`-user product oracle: runs `u` completely independent instances of `o : OracleImpl O`. -/
def multiUserOracle {I : Type} {O : OracleSpec I} (u : Nat) (o : OracleImpl O) :
    OracleImpl (MultiUserSpec u O) where
  stateType := Fin u → o.stateType
  initialState := distFinProd u (fun _ => o.initialState)
  queries p st :=
    (o.queries p.2 (st p.1)).map fun (r, s') =>
      (r, fun m => if m = p.1 then s' else st m)

/-- `u`-user product indistinguishability game lifting `G : IndGame O` to `u` independent users. -/
def multiUserGame {I : Type} {O : OracleSpec I} (u : Nat) (G : IndGame O) :
    IndGame (MultiUserSpec u O) where
  left  := multiUserOracle u G.left
  right := multiUserOracle u G.right

/-! ## 2. Computable Oracle Implementations -/

/-- An executable oracle implementation over primitive operations `Op`: both `initialState` and
`queries` are explicit `Comp` programs, so a constructive reduction can simulate sibling users
without `Classical.choice`! -/
structure ComputableOracleImpl {OpI I : Type} (Op : OracleSpec OpI) (O : OracleSpec I) where
  /-- State type of a single oracle instance. -/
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
a stateless `ReductionComp Op O₁ S α`. -/
def liftAdversaryComp {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {S α : Type} :
    AdversaryComp Op EmptySpec α → ReductionComp Op O₁ S α
  | .pure a => .pure a
  | .call (.oracle q) _ => Empty.elim q
  | .call (.rand r) k => .call (.rand r) (fun x => liftAdversaryComp (k x))
  | .call (.op p) k => .call (.op p) (fun x => liftAdversaryComp (k x))

/-- Semantic lemma: `evalReduction` distributes over `Comp.bind`. -/
private theorem evalReduction_bind {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁}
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
      funext ⟨r, s₁'⟩
      exact ih r (st.1, s₁')
    | rand r =>
      simp only [Comp.bind, OracleReduction.evalReduction, Dist.bind_assoc]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x
      exact ih x st
    | op p => exact ih (evalOp p) st
    | getState => exact ih st.1 st
    | setState sR' => exact ih () (sR', st.2)

/-- Semantic lemma: evaluating `liftAdversaryComp c` leaves both reduction state `sR` and
underlying oracle state `s₁` unchanged, and yields the exact distribution of `c`! -/
private theorem evalReduction_liftAdversaryComp {OpI I₁ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} (evalOp : OpEval Op) (o₁ : OracleImpl O₁) {S α : Type}
    (c : AdversaryComp Op EmptySpec α) (st : S × o₁.stateType) :
    OracleReduction.evalReduction evalOp o₁.queries (liftAdversaryComp c) st =
    ((OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c ()).map Prod.fst).map
      (fun a => (a, st)) := by
  induction c with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q' => exact Empty.elim q'
    | op p => exact ih (evalOp p)
    | rand r =>
      simp only [liftAdversaryComp, OracleReduction.evalReduction,
        OracleReduction.evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x
      exact ih x

/-- Helper: execute `u` independent `AdversaryComp Op EmptySpec α` programs to build `Fin u → α`. -/
def compFinProd {OpI α : Type} {Op : OracleSpec OpI} :
    (u : Nat) → (Fin u → AdversaryComp Op EmptySpec α) → AdversaryComp Op EmptySpec (Fin u → α)
  | 0, _ => Comp.pure (fun i => Fin.elim0 i)
  | u + 1, cs =>
    (cs 0).bind fun x0 =>
    (compFinProd u (fun j => cs j.succ)).bind fun rest =>
      Comp.pure (Fin.cases x0 rest)

/-- Semantic lemma: running `compFinProd u cs` matches `distFinProd u` of each coordinate's
evaluated distribution! -/
private theorem evalAdversaryState_compFinProd {OpI α : Type} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) :
    ∀ (u : Nat) (cs : Fin u → AdversaryComp Op EmptySpec α),
      (OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) (compFinProd u cs) ()).map Prod.fst =
      distFinProd u (fun j =>
        (OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) (cs j) ()).map Prod.fst)
  | 0, _ => rfl
  | u + 1, cs => by
    simp only [compFinProd, distFinProd]
    have hbind : ∀ {β γ : Type} (c₁ : AdversaryComp Op EmptySpec β) (c₂ : β → AdversaryComp Op EmptySpec γ),
        (OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) (c₁.bind c₂) ()).map Prod.fst =
        ((OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c₁ ()).map Prod.fst).bind
          (fun x => (OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) (c₂ x) ()).map Prod.fst) := by
      intro β γ c₁ c₂
      induction c₁ with
      | pure a => rfl
      | call q k ih =>
        cases q with
        | oracle q' => exact Empty.elim q'
        | op p => exact ih (evalOp p)
        | rand r =>
          simp only [Comp.bind, OracleReduction.evalAdversaryState, Dist.map_bind, Dist.bind_assoc]
          apply congrArg (Dist.bind (RandSpec.toDist r))
          funext x
          exact ih x
    rw [hbind]
    apply congrArg (Dist.bind _)
    funext x0
    rw [hbind, evalAdversaryState_compFinProd evalOp u (fun j => cs j.succ)]
    simp only [OracleReduction.evalAdversaryState, Dist.map, Dist.pure_bind]

/-- Helper: lift `AdversaryComp Op EmptySpec α` to `AdversaryComp Op O₁ α` (no oracle queries). -/
def liftEmptyToAdversary {OpI I₁ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {α : Type} :
    AdversaryComp Op EmptySpec α → AdversaryComp Op O₁ α
  | .pure a => .pure a
  | .call (.oracle q) _ => Empty.elim q
  | .call (.rand r) k => .call (.rand r) (fun x => liftEmptyToAdversary (k x))
  | .call (.op p) k => .call (.op p) (fun x => liftEmptyToAdversary (k x))

/-- Semantic lemma: `evalAdversaryState` of `liftEmptyToAdversary c` leaves `s₁` untouched! -/
private theorem evalAdversaryState_liftEmpty {OpI I₁ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} (evalOp : OpEval Op) (o₁ : OracleImpl O₁) {α : Type}
    (c : AdversaryComp Op EmptySpec α) (s₁ : o₁.stateType) :
    OracleReduction.evalAdversaryState evalOp o₁.queries (liftEmptyToAdversary c) s₁ =
    ((OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c ()).map Prod.fst).map
      (fun a => (a, s₁)) := by
  induction c with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q' => exact Empty.elim q'
    | op p => exact ih (evalOp p)
    | rand r =>
      simp only [liftEmptyToAdversary, OracleReduction.evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x
      exact ih x

/-! ## 3. Multi-User Hybrid Oracles & Zero-Choice Hybrid Reduction -/

/-- `k`-th hybrid multi-user oracle (`0 ≤ k ≤ u`):
users `j < k` run `oR`; users `j ≥ k` run `oL`. -/
def multiUserHybrid {I : Type} {O : OracleSpec I} (u : Nat)
    (oL oR : OracleImpl O) (k : Fin (u + 1)) :
    OracleImpl (MultiUserSpec u O) where
  stateType := Fin u → oL.stateType ⊕ oR.stateType
  initialState :=
    distFinProd u (fun j =>
      if j.val < k.val then oR.initialState.map Sum.inr else oL.initialState.map Sum.inl)
  queries p st :=
    match st p.1 with
    | .inl sL =>
      (oL.queries p.2 sL).map fun (r, sL') =>
        (r, fun m => if m = p.1 then .inl sL' else st m)
    | .inr sR =>
      (oR.queries p.2 sR).map fun (r, sR') =>
        (r, fun m => if m = p.1 then .inr sR' else st m)

/-- Explicit computable `i`-th hybrid reduction (`i : Fin u`) from `MultiUserSpec u O` to `O`:
- Initializes users `j < i` using `cR.initialState` (`some (.inr sR)`),
  user `i` as `none` (delegated to the external single-user challenge oracle!),
  and users `j > i` using `cL.initialState` (`some (.inl sL)`).
- On query `(j, q)`: forwards to the challenge oracle if `j = i`, otherwise runs `cL` or `cR`
  locally and updates `st j`. -/
def multiUserHybridStepRed {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (u : Nat) (i : Fin u) (cL cR : ComputableOracleImpl Op O) :
    OracleReduction Op O (MultiUserSpec u O) where
  stateType := Fin u → Option (cL.stateType ⊕ cR.stateType)
  initialState :=
    liftEmptyToAdversary <|
      compFinProd u (fun j =>
        if j = i then Comp.pure none
        else if j.val < i.val then cR.initialState.bind fun sR => Comp.pure (some (.inr sR))
        else cL.initialState.bind fun sL => Comp.pure (some (.inl sL)))
  queries p :=
    if p.1 = i then
      ReductionComp.query p.2
    else
      ReductionComp.get.bind fun st =>
      match st p.1 with
      | some (.inl sL) =>
        (liftAdversaryComp (cL.queries p.2 sL)).bind fun (r, sL') =>
        (ReductionComp.set (fun m => if m = p.1 then some (.inl sL') else st m)).bind fun _ =>
          Comp.pure r
      | some (.inr sR) =>
        (liftAdversaryComp (cR.queries p.2 sR)).bind fun (r, sR') =>
        (ReductionComp.set (fun m => if m = p.1 then some (.inr sR') else st m)).bind fun _ =>
          Comp.pure r
      | none =>
        ReductionComp.query p.2

/-- Explicit `u`-member multi-user hybrid reduction family (weight `u`, **zero `Classical.choice`**). -/
def multiUser_hybrid_family {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (u : Nat) (cL cR : ComputableOracleImpl Op O) :
    ReductionFamily Op O (MultiUserSpec u O) :=
  ReductionFamily.family u fun i =>
    ReductionFamily.single ⟨multiUserHybridStepRed u i cL cR, false⟩

/-- Weight of `multiUser_hybrid_family u cL cR` equals `u`. -/
theorem multiUser_hybrid_family_weight {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (u : Nat) (cL cR : ComputableOracleImpl Op O) :
    (multiUser_hybrid_family u cL cR).weight = u := by
  dsimp only [multiUser_hybrid_family, ReductionFamily.weight]
  induction u with
  | zero => rfl
  | succ k ih => simp only [ReductionFamily.sumFinNat, ih]

/-- Standalone executable **multi-user-to-single-user hybrid reduction** (`u > 0`):
samples a random target user `i ← Fin u` and embeds the single-user challenge at user `i`! -/
def multiUser_hybrid_red {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (u : Nat) (hu : 0 < u) (cL cR : ComputableOracleImpl Op O) :
    WinReduction Op O (MultiUserSpec u O) Bool Bool :=
  (multiUser_hybrid_family u cL cR).combine (by rw [multiUser_hybrid_family_weight]; exact hu)

#audit_constructive multiUser_hybrid_red

/-! ## 4. Soundness of the Multi-User Hybrid Proof -/

/-- Endpoint 0: `multiUserOracle u oL ≈ multiUserHybrid u oL oR 0`. -/
private theorem multiUser_start_obsEq {I : Type} {O : OracleSpec I}
    (u : Nat) (oL oR : OracleImpl O) :
    ObsEq (multiUserOracle u oL) (multiUserHybrid u oL oR 0) := by
  obs_eq_by_abstraction (fun (st : Fin u → oL.stateType) (j : Fin u) =>
    (Sum.inl (st j) : oL.stateType ⊕ oR.stateType))
  refine ⟨?_, ?_⟩
  · simp only [multiUserOracle, multiUserHybrid, Fin.val_zero, Nat.not_lt_zero, ↓reduceIte]
    exact distFinProd_map u (fun _ => oL.initialState) (fun _ s => Sum.inl s)
  · intro ⟨j, q⟩ st
    simp only [multiUserOracle, multiUserHybrid, Dist.map_map]
    congr 1; funext ⟨r, s'⟩
    dsimp only [mapSecond]
    congr 1; funext m
    by_cases hm : m = j <;> simp [hm]

/-- Endpoint `u`: `multiUserHybrid u oL oR (Fin.last u) ≈ multiUserOracle u oR`. -/
private theorem multiUser_end_obsEq {I : Type} {O : OracleSpec I}
    (u : Nat) (oL oR : OracleImpl O) :
    ObsEq (multiUserHybrid u oL oR (Fin.last u)) (multiUserOracle u oR) := by
  apply ObsClose.symm
  obs_eq_by_abstraction (fun (st : Fin u → oR.stateType) (j : Fin u) =>
    (Sum.inr (st j) : oL.stateType ⊕ oR.stateType))
  refine ⟨?_, ?_⟩
  · simp only [multiUserOracle, multiUserHybrid, Fin.val_last]
    have hlt : (fun j : Fin u => if j.val < u then oR.initialState.map Sum.inr else oL.initialState.map Sum.inl) =
        fun _ => oR.initialState.map Sum.inr := by
      funext j; simp [j.isLt]
    rw [hlt]
    exact distFinProd_map u (fun _ => oR.initialState) (fun _ s => Sum.inr s)
  · intro ⟨j, q⟩ st
    simp only [multiUserOracle, multiUserHybrid, Dist.map_map]
    congr 1; funext ⟨r, s'⟩
    dsimp only [mapSecond]
    congr 1; funext m
    by_cases hm : m = j <;> simp [hm]

/-- Helper: `evalAdversaryState` of `c.bind (fun x => Comp.pure (f x))` equals `map f`. -/
private theorem evalAdversaryState_bind_pure {OpI α β : Type} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) (c : AdversaryComp Op EmptySpec α) (f : α → β) :
    (OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q)
      (c.bind fun x => Comp.pure (f x)) ()).map Prod.fst =
    ((OracleReduction.evalAdversaryState evalOp (fun q => Empty.elim q) c ()).map Prod.fst).map f := by
  induction c with
  | pure a => rfl
  | call q k ih =>
    cases q with
    | oracle q' => exact Empty.elim q'
    | op p => exact ih (evalOp p)
    | rand r =>
      simp only [Comp.bind, OracleReduction.evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist r))
      funext x
      exact ih x

/-- Helper: expectation of a function depending only on coordinate `k` under `distFinProd`. -/
private theorem distFinProd_coord_expect {α : Type} (f : α → Rat) :
    ∀ (m : Nat) (ds : Fin m → Dist α) (k : Fin m),
      (distFinProd m ds).expect (fun st => f (st k)) = (ds k).expect f
  | 0, _, k => Fin.elim0 k
  | m + 1, ds, k => by
    refine Fin.cases (motive := fun k =>
      (distFinProd (m + 1) ds).expect (fun st => f (st k)) = (ds k).expect f) ?_ ?_ k
    · simp only [distFinProd, Dist.expect_bind, Dist.expect_map]
      apply congrArg (Dist.expect (ds 0))
      funext a
      simp only [Fin.cases_zero]
      exact Dist.expect_const _ _
    · intro k'
      simp only [distFinProd, Dist.expect_bind, Dist.expect_map]
      have hrest := distFinProd_coord_expect f m (fun r => ds r.succ) k'
      have hstep : (fun a : α => (distFinProd m fun j => ds j.succ).expect
            (fun rest => f (Fin.cases a rest k'.succ))) =
          fun _ => (ds k'.succ).expect f := by
        funext a; exact hrest
      rw [hstep, Dist.expect_const]

/-- Helper: extract a Boolean predicate from `Dist.inSupport`. -/
private theorem inSupport_bool {α : Type} {a : α} {d : Dist α} (P : α → Bool)
    (hs : Dist.inSupport a d) (h : d.expect (fun x => if P x = true then (0 : Rat) else 1) = 0) :
    P a = true := by
  have hz := hs (fun x => if P x = true then (0 : Rat) else 1)
    (fun x => by cases P x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> decide) h
  cases hp : P a
  · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hz; grind
  · rfl

/-- Helper: invariant-guarded deterministic state abstraction implies `ObsEq`. -/
private theorem obsEq_of_inv_abstraction {I : Type} {O : OracleSpec I}
    {o₁ o₂ : OracleImpl O} (inv : o₁.stateType → Prop) (abs : o₁.stateType → o₂.stateType)
    (hinit : o₁.initialState.map abs = o₂.initialState)
    (hinv_init : ∀ st, Dist.inSupport st o₁.initialState → inv st)
    (hstep : ∀ q st, inv st →
      (o₁.queries q st).map (fun x => (x.1, abs x.2)) = o₂.queries q (abs st) ∧
      ∀ next, Dist.inSupport next (o₁.queries q st) → inv next.2) :
    ObsEq o₁ o₂ := by
  intro OpI' Op' evalOp' D _
  have hrun : ∀ (D' : AdversaryComp Op' O Bool) (st : o₁.stateType), inv st →
      (OracleReduction.evalAdversaryState evalOp' o₁.queries D' st).map Prod.fst =
      (OracleReduction.evalAdversaryState evalOp' o₂.queries D' (abs st)).map Prod.fst := by
    intro D'
    induction D' with
    | pure b => intro _ _; rfl
    | call q k ih =>
      intro st hinv
      cases q with
      | op p => exact ih (evalOp' p) st hinv
      | rand r =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
        apply congrArg (Dist.bind (RandSpec.toDist r))
        funext x; exact ih x st hinv
      | oracle p =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
        rcases hstep p st hinv with ⟨hmap, hpres⟩
        rw [← hmap, Dist.bind_map]
        apply Dist.bind_congr_support
        intro next hsupp
        exact ih next.1 next.2 (hpres next hsupp)
  have hEq : AdversaryComp.run evalOp' D o₁ = AdversaryComp.run evalOp' D o₂ := by
    simp only [AdversaryComp.run, AdversaryComp.runWithState,
      ← OracleReduction.evalAdversaryState_eq_simulate, Dist.map_bind]
    rw [← hinit, Dist.bind_map]
    apply Dist.bind_congr_support
    intro st hsupp
    exact hrun D st (hinv_init st hsupp)
  unfold unsignedAdvantage signedAdvantage
  rw [hEq]
  simp only [Rat.sub_self, Rat.abs]
  decide

/-- Left hop for hybrid step `i`:
`multiUserHybridStepRed u i cL cR ◇ cL ≈ multiUserHybrid u cL cR i.castSucc`. -/
private theorem multiUser_step_left_obsEq {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (u : Nat) (i : Fin u) (cL cR : ComputableOracleImpl Op O) :
    ObsEq ((multiUserHybridStepRed u i cL cR).apply evalOp (cL.toOracleImpl evalOp))
      (multiUserHybrid u (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp) i.castSucc) := by
  let oL := cL.toOracleImpl evalOp
  let oR := cR.toOracleImpl evalOp
  let initL : Dist cL.stateType := oL.initialState
  let initR : Dist cR.stateType := oR.initialState
  let prodDist : Dist (Fin u → Option (cL.stateType ⊕ cR.stateType)) :=
    distFinProd u (fun j =>
      if j = i then Dist.pure (none : Option (cL.stateType ⊕ cR.stateType))
      else ((if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl)).map some)
  have hinit_dist : ((multiUserHybridStepRed u i cL cR).apply evalOp oL).initialState =
      prodDist.bind (fun f => initL.map fun sL => (f, sL)) := by
    dsimp only [OracleReduction.apply, multiUserHybridStepRed, prodDist]
    have hlift : ∀ sL : oL.stateType,
        OracleReduction.evalAdversaryState evalOp oL.queries
          (liftEmptyToAdversary (compFinProd u (fun j =>
            if j = i then Comp.pure (none : Option (cL.stateType ⊕ cR.stateType))
            else if j.val < i.val then cR.initialState.bind fun sR => Comp.pure (some (.inr sR))
            else cL.initialState.bind fun sL => Comp.pure (some (.inl sL))))) sL =
        (distFinProd u (fun j =>
          if j = i then Dist.pure (none : Option (cL.stateType ⊕ cR.stateType))
          else ((if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl)).map some)).map
          (fun f => (f, sL)) := by
      intro sL
      rw [evalAdversaryState_liftEmpty, evalAdversaryState_compFinProd]
      congr 1; congr 1; funext j
      by_cases hji : j = i
      · simp [hji, OracleReduction.evalAdversaryState]
      · simp only [hji, ↓reduceIte]
        by_cases hlt : j.val < i.val
        · simp only [hlt, ↓reduceIte, evalAdversaryState_bind_pure]
          simp only [initR, oR, ComputableOracleImpl.toOracleImpl, Dist.map_map]
        · simp only [hlt, ↓reduceIte, evalAdversaryState_bind_pure]
          simp only [initL, oL, ComputableOracleImpl.toOracleImpl, Dist.map_map]
    simp only [hlift, Dist.map]
    exact Dist.bind_comm _ _ _
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_inv_abstraction
    (o₁ := (multiUserHybridStepRed u i cL cR).apply evalOp oL)
    (o₂ := multiUserHybrid u oL oR i.castSucc)
    (fun p : (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cL.stateType =>
      ∀ j : Fin u, j ≠ i → (p.1 j).isSome = true)
    (fun p j => if j = i then Sum.inl p.2 else (p.1 j).getD (Sum.inl p.2))
    ?_ ?_ ?_ evalOp' D hD
  · rw [hinit_dist]
    have hins := distFinProd_insert_at u i (initL.map Sum.inl)
      (fun j => if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl)
    have hEqR : (fun j : Fin u =>
        if j = i then initL.map Sum.inl
        else if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl) =
        fun j : Fin u => if j.val < i.castSucc.val then initR.map Sum.inr else initL.map Sum.inl := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    dsimp only [multiUserHybrid, prodDist]
    change Dist.map _ _ = distFinProd u (fun j => if j.val < i.castSucc.val then initR.map Sum.inr else initL.map Sum.inl)
    rw [← hEqR, ← hins]
    rfl
  · intro st hsupp j hji
    rw [hinit_dist] at hsupp
    apply inSupport_bool (fun y : (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cL.stateType => (y.1 j).isSome) hsupp
    simp only [prodDist, Dist.expect_bind, Dist.expect_map]
    have hconst : (fun a : Fin u → Option (cL.stateType ⊕ cR.stateType) =>
        initL.expect fun _ => if (a j).isSome = true then (0 : Rat) else 1) =
        fun a => if (a j).isSome = true then (0 : Rat) else 1 := by
      funext a; exact Dist.expect_const _ _
    rw [hconst, distFinProd_coord_expect (fun v : Option (cL.stateType ⊕ cR.stateType) =>
      if v.isSome = true then (0 : Rat) else 1)]
    simp only [hji, ↓reduceIte, Dist.expect_map, Option.isSome_some, ↓reduceIte, Dist.expect_const]
  · intro ⟨j, q⟩ ⟨stR, sL⟩ hinv
    by_cases hji : j = i
    · subst hji
      have hq : ((multiUserHybridStepRed u j cL cR).apply evalOp oL).queries (j, q) (stR, sL) =
          (oL.queries q sL).map fun (x : O q × cL.stateType) => (x.1, (stR, x.2)) := by
        simp only [OracleReduction.apply, multiUserHybridStepRed, ↓reduceIte,
          ReductionComp.query, Comp.query, OracleReduction.evalReduction, Dist.map]
        rfl
      rw [hq]
      constructor
      · simp only [multiUserHybrid, ↓reduceIte]
        change Dist.map _ (oL.queries q sL) = _
        apply congrArg (Dist.map · (oL.queries q sL))
        funext ⟨r, sL'⟩
        dsimp only
        congr 1; funext m
        by_cases hmi : m = j
        · simp [hmi]
        · have hsome := hinv m hmi
          cases hmj : stR m with
          | none => simp [hmj] at hsome
          | some v => simp [hmi]; rfl
      · intro next hsupp m hmi
        apply inSupport_bool (fun y : O q × (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cL.stateType => (y.2.1 m).isSome) hsupp
        dsimp only [Dist.map, Dist.bind, Dist.pure]
        have h0 : (fun _ : O q × cL.stateType => if (stR m).isSome = true then (0 : Rat) else 1) = fun _ => 0 := by
          funext _; simp [hinv m hmi]
        exact (congrArg (Dist.expect (oL.queries q sL)) h0).trans (Dist.expect_const _ _)
    · have hsome := hinv j hji
      cases hjv : stR j with
      | none => simp [hjv] at hsome
      | some v =>
        cases v with
        | inl sLj =>
          have hq : ((multiUserHybridStepRed u i cL cR).apply evalOp oL).queries (j, q) (stR, sL) =
              (oL.queries q sLj).map fun (x : O q × cL.stateType) =>
                (x.1, ((fun m => if m = j then some (.inl x.2) else stR m), sL)) := by
            dsimp only [OracleReduction.apply, multiUserHybridStepRed]
            simp only [hji, ↓reduceIte, ReductionComp.get, ReductionComp.set, Comp.query,
              Comp.bind, OracleReduction.evalReduction, hjv]
            rw [evalReduction_bind, evalReduction_liftAdversaryComp]
            simp only [OracleReduction.evalReduction, Dist.map]
            rfl
          rw [hq]
          constructor
          · simp only [multiUserHybrid, hji, ↓reduceIte, hjv, Option.getD_some]
            change Dist.map _ (oL.queries q sLj) = _
            apply congrArg (Dist.map · (oL.queries q sLj))
            funext ⟨r, sLj'⟩
            dsimp only
            congr 1; funext m
            by_cases hmj : m = j
            · subst hmj; simp [hji]; rfl
            · by_cases hmi : m = i <;> simp [hmj, hmi, Ne.symm hji] <;> rfl
          · intro next hsupp m hmi
            apply inSupport_bool (fun y : O q × (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cL.stateType => (y.2.1 m).isSome) hsupp
            dsimp only [Dist.map, Dist.bind, Dist.pure]
            have h0 : (fun x : O q × cL.stateType =>
                if ((if m = j then some (Sum.inl x.2 : cL.stateType ⊕ cR.stateType) else stR m)).isSome = true
                then (0 : Rat) else 1) = fun _ => 0 := by
              funext x
              by_cases hmj : m = j
              · simp [hmj]
              · simp [hmj, hinv m hmi]
            exact (congrArg (Dist.expect (oL.queries q sLj)) h0).trans (Dist.expect_const _ _)
        | inr sRj =>
          have hq : ((multiUserHybridStepRed u i cL cR).apply evalOp oL).queries (j, q) (stR, sL) =
              (oR.queries q sRj).map fun (x : O q × cR.stateType) =>
                (x.1, ((fun m => if m = j then some (.inr x.2) else stR m), sL)) := by
            dsimp only [OracleReduction.apply, multiUserHybridStepRed]
            simp only [hji, ↓reduceIte, ReductionComp.get, ReductionComp.set, Comp.query,
              Comp.bind, OracleReduction.evalReduction, hjv]
            rw [evalReduction_bind, evalReduction_liftAdversaryComp]
            simp only [OracleReduction.evalReduction, Dist.map]
            rfl
          rw [hq]
          constructor
          · simp only [multiUserHybrid, hji, ↓reduceIte, hjv, Option.getD_some]
            change Dist.map _ (oR.queries q sRj) = _
            apply congrArg (Dist.map · (oR.queries q sRj))
            funext ⟨r, sRj'⟩
            dsimp only
            congr 1; funext m
            by_cases hmj : m = j
            · subst hmj; simp [hji]; rfl
            · by_cases hmi : m = i <;> simp [hmj, hmi, Ne.symm hji] <;> rfl
          · intro next hsupp m hmi
            apply inSupport_bool (fun y : O q × (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cL.stateType => (y.2.1 m).isSome) hsupp
            dsimp only [Dist.map, Dist.bind, Dist.pure]
            have h0 : (fun x : O q × cR.stateType =>
                if ((if m = j then some (Sum.inr x.2 : cL.stateType ⊕ cR.stateType) else stR m)).isSome = true
                then (0 : Rat) else 1) = fun _ => 0 := by
              funext x
              by_cases hmj : m = j
              · simp [hmj]
              · simp [hmj, hinv m hmi]
            exact (congrArg (Dist.expect (oR.queries q sRj)) h0).trans (Dist.expect_const _ _)

/-- Right hop for hybrid step `i`:
`multiUserHybridStepRed u i cL cR ◇ cR ≈ multiUserHybrid u cL cR i.succ`. -/
private theorem multiUser_step_right_obsEq {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (u : Nat) (i : Fin u) (cL cR : ComputableOracleImpl Op O) :
    ObsEq ((multiUserHybridStepRed u i cL cR).apply evalOp (cR.toOracleImpl evalOp))
      (multiUserHybrid u (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp) i.succ) := by
  let oL := cL.toOracleImpl evalOp
  let oR := cR.toOracleImpl evalOp
  let initL : Dist cL.stateType := oL.initialState
  let initR : Dist cR.stateType := oR.initialState
  let prodDist : Dist (Fin u → Option (cL.stateType ⊕ cR.stateType)) :=
    distFinProd u (fun j =>
      if j = i then Dist.pure (none : Option (cL.stateType ⊕ cR.stateType))
      else ((if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl)).map some)
  have hinit_dist : ((multiUserHybridStepRed u i cL cR).apply evalOp oR).initialState =
      prodDist.bind (fun f => initR.map fun sR => (f, sR)) := by
    dsimp only [OracleReduction.apply, multiUserHybridStepRed, prodDist]
    have hlift : ∀ sR : oR.stateType,
        OracleReduction.evalAdversaryState evalOp oR.queries
          (liftEmptyToAdversary (compFinProd u (fun j =>
            if j = i then Comp.pure (none : Option (cL.stateType ⊕ cR.stateType))
            else if j.val < i.val then cR.initialState.bind fun sR => Comp.pure (some (.inr sR))
            else cL.initialState.bind fun sL => Comp.pure (some (.inl sL))))) sR =
        (distFinProd u (fun j =>
          if j = i then Dist.pure (none : Option (cL.stateType ⊕ cR.stateType))
          else ((if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl)).map some)).map
          (fun f => (f, sR)) := by
      intro sR
      rw [evalAdversaryState_liftEmpty, evalAdversaryState_compFinProd]
      congr 1; congr 1; funext j
      by_cases hji : j = i
      · simp [hji, OracleReduction.evalAdversaryState]
      · simp only [hji, ↓reduceIte]
        by_cases hlt : j.val < i.val
        · simp only [hlt, ↓reduceIte, evalAdversaryState_bind_pure]
          simp only [initR, oR, ComputableOracleImpl.toOracleImpl, Dist.map_map]
        · simp only [hlt, ↓reduceIte, evalAdversaryState_bind_pure]
          simp only [initL, oL, ComputableOracleImpl.toOracleImpl, Dist.map_map]
    simp only [hlift, Dist.map]
    exact Dist.bind_comm _ _ _
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_inv_abstraction
    (o₁ := (multiUserHybridStepRed u i cL cR).apply evalOp oR)
    (o₂ := multiUserHybrid u oL oR i.succ)
    (fun p : (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cR.stateType =>
      ∀ j : Fin u, j ≠ i → (p.1 j).isSome = true)
    (fun p j => if j = i then Sum.inr p.2 else (p.1 j).getD (Sum.inr p.2))
    ?_ ?_ ?_ evalOp' D hD
  · rw [hinit_dist]
    have hins := distFinProd_insert_at u i (initR.map Sum.inr)
      (fun j => if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl)
    have hEqR : (fun j : Fin u =>
        if j = i then initR.map Sum.inr
        else if j.val < i.val then initR.map Sum.inr else initL.map Sum.inl) =
        fun j : Fin u => if j.val < i.succ.val then initR.map Sum.inr else initL.map Sum.inl := by
      funext j
      by_cases hji : j = i
      · subst hji; simp
      · have hvalne : j.val ≠ i.val := fun h => hji (Fin.ext h)
        have hlt_iff : (j.val < i.val + 1) ↔ (j.val < i.val) := by omega
        simp [hji, hlt_iff]
    dsimp only [multiUserHybrid, prodDist]
    change Dist.map _ _ = distFinProd u (fun j => if j.val < i.succ.val then initR.map Sum.inr else initL.map Sum.inl)
    rw [← hEqR, ← hins]
    rfl
  · intro st hsupp j hji
    rw [hinit_dist] at hsupp
    apply inSupport_bool (fun y : (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cR.stateType => (y.1 j).isSome) hsupp
    simp only [prodDist, Dist.expect_bind, Dist.expect_map]
    have hconst : (fun a : Fin u → Option (cL.stateType ⊕ cR.stateType) =>
        initR.expect fun _ => if (a j).isSome = true then (0 : Rat) else 1) =
        fun a => if (a j).isSome = true then (0 : Rat) else 1 := by
      funext a; exact Dist.expect_const _ _
    rw [hconst, distFinProd_coord_expect (fun v : Option (cL.stateType ⊕ cR.stateType) =>
      if v.isSome = true then (0 : Rat) else 1)]
    simp only [hji, ↓reduceIte, Dist.expect_map, Option.isSome_some, ↓reduceIte, Dist.expect_const]
  · intro ⟨j, q⟩ ⟨stR, sR⟩ hinv
    by_cases hji : j = i
    · subst hji
      have hq : ((multiUserHybridStepRed u j cL cR).apply evalOp oR).queries (j, q) (stR, sR) =
          (oR.queries q sR).map fun (x : O q × cR.stateType) => (x.1, (stR, x.2)) := by
        simp only [OracleReduction.apply, multiUserHybridStepRed, ↓reduceIte,
          ReductionComp.query, Comp.query, OracleReduction.evalReduction, Dist.map]
        rfl
      rw [hq]
      constructor
      · simp only [multiUserHybrid, ↓reduceIte]
        change Dist.map _ (oR.queries q sR) = _
        apply congrArg (Dist.map · (oR.queries q sR))
        funext ⟨r, sR'⟩
        dsimp only
        congr 1; funext m
        by_cases hmi : m = j
        · simp [hmi]
        · have hsome := hinv m hmi
          cases hmj : stR m with
          | none => simp [hmj] at hsome
          | some v => simp [hmi]; rfl
      · intro next hsupp m hmi
        apply inSupport_bool (fun y : O q × (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cR.stateType => (y.2.1 m).isSome) hsupp
        dsimp only [Dist.map, Dist.bind, Dist.pure]
        have h0 : (fun _ : O q × cR.stateType => if (stR m).isSome = true then (0 : Rat) else 1) = fun _ => 0 := by
          funext _; simp [hinv m hmi]
        exact (congrArg (Dist.expect (oR.queries q sR)) h0).trans (Dist.expect_const _ _)
    · have hsome := hinv j hji
      cases hjv : stR j with
      | none => simp [hjv] at hsome
      | some v =>
        cases v with
        | inl sLj =>
          have hq : ((multiUserHybridStepRed u i cL cR).apply evalOp oR).queries (j, q) (stR, sR) =
              (oL.queries q sLj).map fun (x : O q × cL.stateType) =>
                (x.1, ((fun m => if m = j then some (.inl x.2) else stR m), sR)) := by
            dsimp only [OracleReduction.apply, multiUserHybridStepRed]
            simp only [hji, ↓reduceIte, ReductionComp.get, ReductionComp.set, Comp.query,
              Comp.bind, OracleReduction.evalReduction, hjv]
            rw [evalReduction_bind, evalReduction_liftAdversaryComp]
            simp only [OracleReduction.evalReduction, Dist.map]
            rfl
          rw [hq]
          constructor
          · simp only [multiUserHybrid, hji, ↓reduceIte, hjv, Option.getD_some]
            change Dist.map _ (oL.queries q sLj) = _
            apply congrArg (Dist.map · (oL.queries q sLj))
            funext ⟨r, sLj'⟩
            dsimp only
            congr 1; funext m
            by_cases hmj : m = j
            · subst hmj; simp [hji]; rfl
            · by_cases hmi : m = i <;> simp [hmj, hmi, Ne.symm hji] <;> rfl
          · intro next hsupp m hmi
            apply inSupport_bool (fun y : O q × (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cR.stateType => (y.2.1 m).isSome) hsupp
            dsimp only [Dist.map, Dist.bind, Dist.pure]
            have h0 : (fun x : O q × cL.stateType =>
                if ((if m = j then some (Sum.inl x.2 : cL.stateType ⊕ cR.stateType) else stR m)).isSome = true
                then (0 : Rat) else 1) = fun _ => 0 := by
              funext x
              by_cases hmj : m = j
              · simp [hmj]
              · simp [hmj, hinv m hmi]
            exact (congrArg (Dist.expect (oL.queries q sLj)) h0).trans (Dist.expect_const _ _)
        | inr sRj =>
          have hq : ((multiUserHybridStepRed u i cL cR).apply evalOp oR).queries (j, q) (stR, sR) =
              (oR.queries q sRj).map fun (x : O q × cR.stateType) =>
                (x.1, ((fun m => if m = j then some (.inr x.2) else stR m), sR)) := by
            dsimp only [OracleReduction.apply, multiUserHybridStepRed]
            simp only [hji, ↓reduceIte, ReductionComp.get, ReductionComp.set, Comp.query,
              Comp.bind, OracleReduction.evalReduction, hjv]
            rw [evalReduction_bind, evalReduction_liftAdversaryComp]
            simp only [OracleReduction.evalReduction, Dist.map]
            rfl
          rw [hq]
          constructor
          · simp only [multiUserHybrid, hji, ↓reduceIte, hjv, Option.getD_some]
            change Dist.map _ (oR.queries q sRj) = _
            apply congrArg (Dist.map · (oR.queries q sRj))
            funext ⟨r, sRj'⟩
            dsimp only
            congr 1; funext m
            by_cases hmj : m = j
            · subst hmj; simp [hji]; rfl
            · by_cases hmi : m = i <;> simp [hmj, hmi, Ne.symm hji] <;> rfl
          · intro next hsupp m hmi
            apply inSupport_bool (fun y : O q × (Fin u → Option (cL.stateType ⊕ cR.stateType)) × cR.stateType => (y.2.1 m).isSome) hsupp
            dsimp only [Dist.map, Dist.bind, Dist.pure]
            have h0 : (fun x : O q × cR.stateType =>
                if ((if m = j then some (Sum.inr x.2 : cL.stateType ⊕ cR.stateType) else stR m)).isSome = true
                then (0 : Rat) else 1) = fun _ => 0 := by
              funext x
              by_cases hmj : m = j
              · simp [hmj]
              · simp [hmj, hinv m hmi]
            exact (congrArg (Dist.expect (oR.queries q sRj)) h0).trans (Dist.expect_const _ _)

/-- **Generic Constructive Multi-User Hybrid Proof Tree (`multiUser_hybrid_proof`)**:
reduces `u`-user indistinguishability of ANY computable game `(cL, cR)` to single-user
indistinguishability `(cL, cR)` via `IndProof.longStep u` with `u` hybrid steps and zero
statistical loss! -/
def multiUser_hybrid_proof {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (u : Nat) (cL cR : ComputableOracleImpl Op O) :
    IndProof evalOp
      (IndAssumptions.single (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp))
      WinAssumptions.empty .top
      (multiUserOracle u (cL.toOracleImpl evalOp))
      (multiUserOracle u (cR.toOracleImpl evalOp)) :=
  IndProof.longStep u
    (multiUserHybrid u (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp))
    (multiUserOracle u (cL.toOracleImpl evalOp))
    (multiUserOracle u (cR.toOracleImpl evalOp))
    (IndProof.ofObsEq (multiUser_start_obsEq u (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp)))
    (IndProof.ofObsEq (multiUser_end_obsEq u (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp)))
    (fun i =>
      IndProof.trans ((multiUserHybridStepRed u i cL cR).apply evalOp (cL.toOracleImpl evalOp)) .top
        (IndProof.ofObsEq (ObsClose.symm (multiUser_step_left_obsEq evalOp u i cL cR)))
        (IndProof.trans ((multiUserHybridStepRed u i cL cR).apply evalOp (cR.toOracleImpl evalOp)) .top
          (IndProof.reduction (multiUserHybridStepRed u i cL cR) .top .top
            (fun _ _ => Comp.QueryLe.top _ _) (IndProof.assumption () .top))
          (IndProof.ofObsEq (multiUser_step_right_obsEq evalOp u i cL cR))))

/-- Helper: `((u : Rat) * x).abs = (u : Rat) * x.abs` for `u : Nat`. -/
private theorem rat_abs_natMul (u : Nat) (x : Rat) :
    ((u : Rat) * x).abs = (u : Rat) * x.abs := by
  have habs_nn : ∀ r : Rat, 0 ≤ r → r.abs = r := by
    intro r hr; rw [Rat.abs]; grind
  have hu : (0 : Rat) ≤ (u : Rat) := rat_natCast_nonneg u
  by_cases hx : 0 ≤ x
  · have hmul : 0 ≤ (u : Rat) * x := Rat.mul_nonneg hu hx
    rw [habs_nn _ hmul, habs_nn _ hx]
  · have hx' : 0 ≤ -x := by grind
    have hmul : 0 ≤ -((u : Rat) * x) := by
      have : -((u : Rat) * x) = (u : Rat) * (-x) := by grind
      rw [this]; exact Rat.mul_nonneg hu hx'
    rw [← rat_abs_neg ((u : Rat) * x), habs_nn _ hmul,
        ← rat_abs_neg x, habs_nn _ hx']
    grind

/-- Helper: applying `OracleReduction.identity` preserves `signedAdvantage`. -/
private theorem signedAdvantage_identity_red {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (A : AdversaryComp Op O Bool) (oL oR : OracleImpl O) :
    signedAdvantage evalOp ((OracleReduction.identity Op O).applyToAdversary A) oL oR =
    signedAdvantage evalOp A oL oR := by
  have hprob : ∀ (o : OracleImpl O),
      Dist.probBool (AdversaryComp.run evalOp ((OracleReduction.identity Op O).applyToAdversary A) o) =
      Dist.probBool (AdversaryComp.run evalOp A o) := by
    intro o
    have h1 := OracleReduction.goodDoubleAction evalOp (OracleReduction.identity Op O) o A
    rw [← h1]
    have hid : ObsEq ((OracleReduction.identity Op O).apply evalOp o) o := by
      obs_eq_by_abstraction (fun p : Unit × o.stateType => p.2)
      refine ⟨?_, ?_⟩
      · simp only [OracleReduction.apply, OracleReduction.identity,
          OracleReduction.evalAdversaryState, Dist.map]
        rfl
      · intro q ⟨u, s⟩
        cases u
        simp only [OracleReduction.apply, OracleReduction.identity, ReductionComp.query,
          Comp.query, OracleReduction.evalReduction, Dist.map]
        rfl
    have hobs := hid evalOp A (Comp.QueryLe.top _ _)
    unfold unsignedAdvantage signedAdvantage at hobs
    rw [Rat.abs] at hobs
    grind
  simp only [signedAdvantage, hprob]

/-- **Generic Single-User to Multi-User Security Theorem (`singleUser_to_multiUser_security`)**:
for ANY computable indistinguishability game `(cL, cR)`, any `u > 0`, and ANY adversary `D`
interacting with `u` independent users:
`adv(D, MultiUser u (cL, cR)) ≤ u * adv(multiUser_hybrid_red u hu cL cR (D), (cL, cR))`! -/
theorem singleUser_to_multiUser_security {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (u : Nat) (hu : 0 < u)
    (cL cR : ComputableOracleImpl Op O)
    (D : AdversaryComp Op (MultiUserSpec u O) Bool) :
    unsignedAdvantage evalOp D
      (multiUserOracle u (cL.toOracleImpl evalOp))
      (multiUserOracle u (cR.toOracleImpl evalOp)) ≤
    (u : Rat) * unsignedAdvantage evalOp
      ((multiUser_hybrid_red u hu cL cR).applyToAdversary D)
      (cL.toOracleImpl evalOp) (cR.toOracleImpl evalOp) := by
  let oL := cL.toOracleImpl evalOp
  let oR := cR.toOracleImpl evalOp
  have hsound := computationalSoundness_ind (multiUser_hybrid_proof evalOp u cL cR) D (Comp.QueryLe.top _ _)
  have hwin : (compileInd (multiUser_hybrid_proof evalOp u cL cR)).winSum evalOp D = 0 := rfl
  have hstat : (compileInd (multiUser_hybrid_proof evalOp u cL cR)).statLoss = 0 := by
    dsimp only [multiUser_hybrid_proof, IndProof.longStep, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.family]
    have hsum0 : sumRat ((List.finRange u).map fun _ : Fin u => ((0 : Rat) + ((0 : Rat) + 0))) = 0 := by
      have hconst : ((List.finRange u).map fun _ : Fin u => ((0 : Rat) + ((0 : Rat) + 0))) =
          (List.finRange u).map fun _ => (0 : Rat) := by
        apply List.map_congr_left; intro _ _; grind
      rw [hconst, sumRat_map_const]; grind
    rw [hsum0]; grind
  have hred : (compileInd (multiUser_hybrid_proof evalOp u cL cR)).indUnsignedSum evalOp D =
      (u : Rat) * unsignedAdvantage evalOp
        ((multiUser_hybrid_red u hu cL cR).applyToAdversary D) oL oR := by
    have hwa_eq : reductionFamilyWeightedAdvantage evalOp
        ((compileInd (multiUser_hybrid_proof evalOp u cL cR)).indReds ()) D oL oR =
        reductionFamilyWeightedAdvantage evalOp (multiUser_hybrid_family u cL cR) D oL oR := by
      dsimp only [multiUser_hybrid_proof, IndProof.longStep, compileInd, IndProof.ofObsEq,
        IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
        IndReductionBundle.family, IndAssumptions.single, multiUser_hybrid_family]
      simp only [↓reduceDIte, reductionFamilyWeightedAdvantage_append,
        reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_family,
        reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single]
      have h0l : ∀ x : Rat, 0 + x = x := fun x => by grind
      have h0r : ∀ x : Rat, x + 0 = x := fun x => by grind
      simp only [h0l, h0r]
      congr 1; apply List.map_congr_left; intro i _
      simp only [OrientedReduction.identity, OrientedReduction.applyToAdversary,
        Bool.false_eq_true, ↓reduceIte]
      have hmapid : ∀ c : AdversaryComp Op O Bool, Comp.map (fun b => b) c = c := by
        intro c
        induction c with
        | pure a => rfl
        | call q k ih =>
          simp only [Comp.map, Comp.bind]
          congr 1; funext x; exact ih x
      rw [hmapid, hmapid]
      exact signedAdvantage_identity_red evalOp ((multiUserHybridStepRed u i cL cR).applyToAdversary D) oL oR
    have hfam_abs : (reductionFamilyWeightedAdvantage evalOp (multiUser_hybrid_family u cL cR) D oL oR).abs =
        (u : Rat) * unsignedAdvantage evalOp
          ((multiUser_hybrid_red u hu cL cR).applyToAdversary D) oL oR := by
      unfold reductionFamilyWeightedAdvantage
      have hpos : 0 < (multiUser_hybrid_family u cL cR).weight := by
        rw [multiUser_hybrid_family_weight]; exact hu
      simp only [hpos, ↓reduceDIte]
      have hcomb : (multiUser_hybrid_family u cL cR).combine hpos =
          multiUser_hybrid_red u hu cL cR := rfl
      rw [hcomb, rat_abs_natMul, multiUser_hybrid_family_weight]
      rfl
    have hsum_single : (compileInd (multiUser_hybrid_proof evalOp u cL cR)).indUnsignedSum evalOp D =
        (reductionFamilyWeightedAdvantage evalOp
          ((compileInd (multiUser_hybrid_proof evalOp u cL cR)).indReds ()) D oL oR).abs := by
      dsimp only [IndReductionBundle.indUnsignedSum, IndAssumptions.single]
      simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil]
      have h0r : ∀ x : Rat, x + 0 = x := fun x => by grind
      rw [h0r]
    exact hsum_single.trans ((congrArg Rat.abs hwa_eq).trans hfam_abs)
  rw [hred, hwin, hstat] at hsound
  grind

end ConstructiveCrypto.Examples
