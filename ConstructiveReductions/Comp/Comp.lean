import ConstructiveReductions.Comp.ENat

/-!
# Computable Oracle Computations (`Comp`)

A lightweight, 100% computable free monad over an oracle interface `OracleSpec I := I → Type`.
Unlike noncomputable `PMF`-embedding monads, `Comp` stays strictly in `Type` with zero
`Classical.choice`, supports arbitrary query-response types, and carries an inductive
oracle-query counting predicate `QueryLe` that requires no `sSup` or finiteness assumptions.
-/

namespace ConstructiveReductions

/-- An oracle interface mapping each query `i : I` to its response type `O i`. -/
abbrev OracleSpec (I : Type) : Type 1 := I → Type

/-- The empty oracle interface (no queries allowed). -/
def EmptySpec : OracleSpec Empty := Empty.elim

/-- Computable free monad of interactive computations querying oracle interface `O`. -/
inductive Comp {I : Type} (O : OracleSpec I) (α : Type) : Type where
  /-- Terminate immediately with return value `a`. -/
  | pure (a : α) : Comp O α
  /-- Issue oracle query `q` and pass the response to continuation `k`. -/
  | call (q : I) (k : O q → Comp O α) : Comp O α

namespace Comp

/-- Issue a single oracle query `q` and return its response. -/
@[inline] def query {I : Type} {O : OracleSpec I} (q : I) : Comp O (O q) :=
  Comp.call q Comp.pure

/-- Monadic bind on `Comp`. -/
def bind {I : Type} {O : OracleSpec I} {α β : Type} :
    Comp O α → (α → Comp O β) → Comp O β
  | .pure a, f => f a
  | .call q k, f => .call q (fun r => bind (k r) f)

/-- Functorial map on `Comp`. -/
def map {I : Type} {O : OracleSpec I} {α β : Type} (f : α → β) (c : Comp O α) : Comp O β :=
  bind c (fun a => .pure (f a))

instance {I : Type} {O : OracleSpec I} : Monad (Comp O) where
  pure := Comp.pure
  bind := Comp.bind
  map := Comp.map

@[simp] theorem pure_bind {I : Type} {O : OracleSpec I} {α β : Type}
    (a : α) (f : α → Comp O β) :
    (Comp.pure a : Comp O α).bind f = f a := rfl

@[simp] theorem call_bind {I : Type} {O : OracleSpec I} {α β : Type}
    (q : I) (k : O q → Comp O α) (f : α → Comp O β) :
    (Comp.call q k).bind f = Comp.call q (fun r => (k r).bind f) := rfl

@[simp] theorem bind_pure {I : Type} {O : OracleSpec I} {α : Type}
    (c : Comp O α) : c.bind Comp.pure = c := by
  induction c with
  | pure a => rfl
  | call q k ih => simp only [call_bind]; congr 1; funext r; exact ih r

@[simp] theorem bind_assoc {I : Type} {O : OracleSpec I} {α β γ : Type}
    (c : Comp O α) (f : α → Comp O β) (g : β → Comp O γ) :
    (c.bind f).bind g = c.bind (fun a => (f a).bind g) := by
  induction c with
  | pure a => rfl
  | call q k ih => simp only [call_bind]; congr 1; funext r; exact ih r

@[simp] theorem map_pure {I : Type} {O : OracleSpec I} {α β : Type}
    (f : α → β) (a : α) : (Comp.pure a : Comp O α).map f = Comp.pure (f a) := rfl

@[simp] theorem map_call {I : Type} {O : OracleSpec I} {α β : Type}
    (f : α → β) (q : I) (k : O q → Comp O α) :
    (Comp.call q k).map f = Comp.call q (fun r => (k r).map f) := rfl

@[simp] theorem map_bind {I : Type} {O : OracleSpec I} {α β γ : Type}
    (f : β → γ) (c : Comp O α) (g : α → Comp O β) :
    (c.bind g).map f = c.bind (fun a => (g a).map f) := by
  unfold map
  exact bind_assoc c g (fun b => Comp.pure (f b))

@[simp] theorem map_map {I : Type} {O : OracleSpec I} {α β γ : Type}
    (g : β → γ) (f : α → β) (c : Comp O α) :
    (c.map f).map g = c.map (fun a => g (f a)) := by
  unfold map
  rw [bind_assoc]
  rfl

instance {I : Type} {O : OracleSpec I} : LawfulMonad (Comp O) := LawfulMonad.mk'
  (id_map := fun c => by unfold Functor.map; exact bind_pure c)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun c f g => bind_assoc c f g)

/-- Implementation of oracle interface `O` into a monad `m`. -/
abbrev QueryImpl {I : Type} (O : OracleSpec I) (m : Type → Type) : Type :=
  (q : I) → m (O q)

/-- Interpret a `Comp O α` computation into any monad `m` using handler `impl`. -/
def simulate {I : Type} {O : OracleSpec I} {m : Type → Type} [Monad m] {α : Type}
    (impl : QueryImpl O m) : Comp O α → m α
  | .pure a => Pure.pure a
  | .call q k => impl q >>= fun r => simulate impl (k r)

@[simp] theorem simulate_pure {I : Type} {O : OracleSpec I} {m : Type → Type} [Monad m] {α : Type}
    (impl : QueryImpl O m) (a : α) :
    simulate impl (Comp.pure a) = Pure.pure a := rfl

@[simp] theorem simulate_call {I : Type} {O : OracleSpec I} {m : Type → Type} [Monad m] {α : Type}
    (impl : QueryImpl O m) (q : I) (k : O q → Comp O α) :
    simulate impl (Comp.call q k) = impl q >>= fun r => simulate impl (k r) := rfl

@[simp] theorem simulate_query {I : Type} {O : OracleSpec I} {m : Type → Type}
    [Monad m] [LawfulMonad m] (impl : QueryImpl O m) (q : I) :
    simulate impl (Comp.query q) = impl q := by
  simp [Comp.query]

theorem simulate_bind {I : Type} {O : OracleSpec I} {m : Type → Type}
    [Monad m] [LawfulMonad m] {α β : Type}
    (impl : QueryImpl O m) (c : Comp O α) (f : α → Comp O β) :
    simulate impl (c.bind f) = simulate impl c >>= fun a => simulate impl (f a) := by
  induction c with
  | pure a => simp
  | call q k ih =>
    simp only [call_bind, simulate_call, LawfulMonad.bind_assoc]
    congr 1; funext r; exact ih r

theorem simulate_map {I : Type} {O : OracleSpec I} {m : Type → Type}
    [Monad m] [LawfulMonad m] {α β : Type}
    (impl : QueryImpl O m) (f : α → β) (c : Comp O α) :
    simulate impl (c.map f) = f <$> simulate impl c := by
  unfold map
  rw [simulate_bind]
  simp only [simulate_pure, bind_pure_comp]

/-- Inductive query-count upper bound: `QueryLe count q c` holds when every execution path
of `c` makes at most `q` calls satisfying `count i = true`. -/
inductive QueryLe {I : Type} {O : OracleSpec I} (count : I → Bool) :
    {α : Type} → ENat → Comp O α → Prop where
  /-- A pure computation makes zero queries and satisfies any bound `q`. -/
  | pure {α : Type} {q : ENat} (a : α) : QueryLe count q (.pure a)
  /-- A counted oracle call (`count i = true`) consumes one unit of query budget. -/
  | callCount {α : Type} {n : ENat} (i : I) (k : O i → Comp O α) :
      count i = true → (∀ r, QueryLe count n (k r)) → QueryLe count (n + 1) (.call i k)
  /-- An uncounted call (`count i = false`, e.g. randomness or local ops) consumes zero query budget. -/
  | callFree {α : Type} {n : ENat} (i : I) (k : O i → Comp O α) :
      count i = false → (∀ r, QueryLe count n (k r)) → QueryLe count n (.call i k)
  /-- Monotonicity: any bound `n` can be weakened to `m ≥ n`. -/
  | mono {α : Type} {n m : ENat} {c : Comp O α} :
      QueryLe count n c → n ≤ m → QueryLe count m c

/-- Every computation trivially satisfies the unbounded (`ENat.top`) query bound. -/
theorem QueryLe.top {I : Type} {O : OracleSpec I} (count : I → Bool) {α : Type} (c : Comp O α) :
    QueryLe count .top c := by
  induction c with
  | pure a => exact .pure a
  | call i k ih =>
    cases hc : count i with
    | true =>
      have h := QueryLe.callCount i k hc ih
      simpa using h
    | false =>
      exact .callFree i k hc ih

/-- Query bounds add across monadic sequencing `c.bind f`. -/
theorem QueryLe.bind {I : Type} {O : OracleSpec I} {count : I → Bool} {α β : Type}
    {q₁ q₂ : ENat} {c : Comp O α} {f : α → Comp O β}
    (h₁ : QueryLe count q₁ c) (h₂ : ∀ a, QueryLe count q₂ (f a)) :
    QueryLe count (q₁ + q₂) (c.bind f) := by
  induction h₁ with
  | pure a =>
    exact QueryLe.mono (h₂ a) (by rw [ENat.add_comm]; exact ENat.le_add_right _ _)
  | callCount i k hc _ ih =>
    have h := QueryLe.callCount i (fun r => (k r).bind f) hc ih
    rw [ENat.add_assoc, ENat.add_comm (1 : ENat) q₂, ← ENat.add_assoc]
    exact h
  | callFree i k hc _ ih =>
    exact .callFree i (fun r => (k r).bind f) hc ih
  | mono _ hle ih =>
    exact .mono ih (ENat.add_le_add hle (ENat.le_refl q₂))

/-- Mapping a pure function does not change query bounds. -/
theorem QueryLe.map {I : Type} {O : OracleSpec I} {count : I → Bool} {α β : Type}
    {q : ENat} {c : Comp O α} (f : α → β) (h : QueryLe count q c) :
    QueryLe count q (c.map f) := by
  unfold Comp.map
  have h' := QueryLe.bind h (f := fun a => Comp.pure (f a)) (fun a => QueryLe.pure (q := 0) (f a))
  simpa using h'

/-- Any `QueryLe` bound on `Comp.call i k` yields an explicit bound on the continuation. -/
theorem QueryLe.inv_call_true {I : Type} {O : OracleSpec I} {count : I → Bool} {α : Type}
    {n : Nat} {i : I} {k : O i → Comp O α}
    (hc : count i = true) (h : QueryLe count (.ofNat (n + 1)) (.call i k)) :
    ∀ r, QueryLe count (.ofNat n) (k r) := by
  suffices ∀ (q : ENat) (c : Comp O α), QueryLe count q c →
      ∀ {i' : I} {k' : O i' → Comp O α} {m : Nat},
        c = .call i' k' → count i' = true → q ≤ .ofNat (m + 1) →
        ∀ r, QueryLe count (.ofNat m) (k' r) by
    exact this _ _ h rfl hc (ENat.le_refl _)
  intro q c hq
  induction hq with
  | pure => intro _ _ _ hEq; cases hEq
  | @callCount n₀ i₀ k₀ hc₀ hk₀ _ =>
    intro i' k' m hEq _ hle r
    cases hEq
    cases n₀ with
    | ofNat k =>
      have hkm : k ≤ m := by
        have h1 : k + 1 ≤ m + 1 := ENat.ofNat_le_ofNat.mp hle
        omega
      exact QueryLe.mono (hk₀ r) (ENat.le.ofNat hkm)
    | top =>
      cases hle
  | callFree i₀ k₀ hc₀ _ _ =>
    intro i' k' m hEq hct _
    cases hEq
    rw [hc₀] at hct
    cases hct
  | mono _ hle' ih =>
    intro i' k' m hEq hct hle
    exact ih hEq hct (ENat.le_trans hle' hle)

/-- No counted call can occur under query budget `0`. -/
theorem QueryLe.no_call_zero {I : Type} {O : OracleSpec I} {count : I → Bool} {α : Type}
    {i : I} {k : O i → Comp O α}
    (hc : count i = true) (h : QueryLe count (.ofNat 0) (.call i k)) : False := by
  suffices ∀ (q : ENat) (c : Comp O α), QueryLe count q c →
      ∀ {i' : I} {k' : O i' → Comp O α},
        c = .call i' k' → count i' = true → q ≤ .ofNat 0 → False by
    exact this _ _ h rfl hc (ENat.le_refl _)
  intro q c hq
  induction hq with
  | pure => intro _ _ hEq; cases hEq
  | @callCount n₀ i₀ k₀ _ _ _ =>
    intro i' k' hEq _ hle
    cases hEq
    cases n₀ with
    | ofNat k =>
      have h1 : k + 1 ≤ 0 := ENat.ofNat_le_ofNat.mp hle
      omega
    | top => cases hle
  | callFree i₀ k₀ hc₀ _ _ =>
    intro i' k' hEq hct _
    cases hEq
    rw [hc₀] at hct
    cases hct
  | mono _ hle' ih =>
    intro i' k' hEq hct hle
    exact ih hEq hct (ENat.le_trans hle' hle)

/-- A free (non-counted) call preserves the exact query budget. -/
theorem QueryLe.inv_call_false {I : Type} {O : OracleSpec I} {count : I → Bool} {α : Type}
    {q : ENat} {i : I} {k : O i → Comp O α}
    (hc : count i = false) (h : QueryLe count q (.call i k)) :
    ∀ r, QueryLe count q (k r) := by
  suffices ∀ (q' : ENat) (c : Comp O α), QueryLe count q' c →
      ∀ {i' : I} {k' : O i' → Comp O α},
        c = .call i' k' → count i' = false → ∀ r, QueryLe count q' (k' r) by
    exact this _ _ h rfl hc
  intro q' c hq
  induction hq with
  | pure => intro _ _ hEq; cases hEq
  | callCount i₀ k₀ hc₀ _ _ =>
    intro i' k' hEq hcf
    cases hEq
    rw [hc₀] at hcf
    cases hcf
  | callFree i₀ k₀ _ hk₀ _ =>
    intro i' k' hEq _ r
    cases hEq
    exact hk₀ r
  | mono _ hle ih =>
    intro i' k' hEq hcf r
    exact QueryLe.mono (ih hEq hcf r) hle

end Comp

end ConstructiveReductions
