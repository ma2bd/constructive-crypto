import ConstructiveReductions.Semantics.ObsClose

/-!
# Patarin's H-Coefficients Technique (`ConstructiveReductions.Semantics.HCoeff`)

Formalizes **Patarin's H-Coefficients Lemma** natively over `ConstructiveReductions`'s exact finite
rational distributions (`Dist`) and free oracle monad (`AdversaryComp`), with **zero Mathlib**:

- `Transcript O`: ordered query-answer trace `List (Σ q : I, O q)`.
- `runTranscript`: executes any (possibly randomized!) `AdversaryComp` against an `OracleImpl O`
  while recording its query-answer transcript `τ`.
- `interpProb o τ`: exact rational **interpolation probability** that oracle `o` produces the
  answers in `τ` when fed the queries in `τ`.
- `prob_runTranscript_eq`: **Fundamental Transcript Factorization Theorem**:
  `Pr[runTranscript D o = (b, τ)] = advTranscriptProb D b τ * interpProb o τ`.
- `obsClose_of_hCoeff`: **Patarin's H-Coefficients Theorem** — if bad transcripts occur in
  `oIdeal` with probability at most `ε₁`, and every good transcript `τ` of length `≤ q` satisfies
  `interpProb oIdeal τ - interpProb oReal τ ≤ ε₂ * interpProb oIdeal τ` (equivalently
  `interpProb oReal τ ≥ (1 - ε₂) * interpProb oIdeal τ`), then `ObsClose oReal oIdeal (.ofNat q) (ε₁ + ε₂)`
  for **all** (even randomized) `q`-query distinguishers!
-/

namespace ConstructiveReductions

/-- An ordered query-answer transcript of interactions with an oracle of signature `O`. -/
abbrev Transcript {I : Type} (O : OracleSpec I) : Type := List (Σ q : I, O q)

/-- Transcript-recording evaluator for `AdversaryComp` from oracle state `s`. -/
def runTranscriptState {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {S : Type} (queries : Comp.QueryImpl O (RandState S)) :
    AdversaryComp Op O Bool → S → Dist (Bool × Transcript O)
  | .pure b, _ => Dist.pure (b, [])
  | .call (.op p) k, s => runTranscriptState evalOp queries (k (evalOp p)) s
  | .call (.rand rd) k, s =>
    (RandSpec.toDist rd).bind fun x => runTranscriptState evalOp queries (k x) s
  | .call (.oracle q) k, s =>
    (queries q s).bind fun (a, s') =>
      (runTranscriptState evalOp queries (k a) s').map fun (b, rest) => (b, ⟨q, a⟩ :: rest)

/-- Run `D` against oracle `o` while recording its full query-answer transcript `τ : Transcript O`. -/
def runTranscript {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o : OracleImpl O) :
    Dist (Bool × Transcript O) :=
  o.initialState.bind fun s₀ => runTranscriptState evalOp o.queries D s₀

/-- First marginal of `runTranscriptState` equals the output distribution of `evalAdversaryState`. -/
theorem runTranscriptState_fst {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {S : Type} (queries : Comp.QueryImpl O (RandState S))
    (D : AdversaryComp Op O Bool) (s : S) :
    (runTranscriptState evalOp queries D s).map Prod.fst =
    (OracleReduction.evalAdversaryState evalOp queries D s).map Prod.fst := by
  induction D generalizing s with
  | pure b => rfl
  | call i k ih =>
    cases i with
    | op p => exact ih (evalOp p) s
    | rand rd =>
      simp only [runTranscriptState, OracleReduction.evalAdversaryState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x s
    | oracle q =>
      simp only [runTranscriptState, OracleReduction.evalAdversaryState, Dist.map_bind, Dist.map_map]
      apply congrArg (Dist.bind (queries q s))
      funext ⟨a, s'⟩
      simpa [Function.comp_def] using ih a s'

/-- First marginal of `runTranscript evalOp D o` equals `AdversaryComp.run evalOp D o`. -/
theorem runTranscript_fst {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o : OracleImpl O) :
    (runTranscript evalOp D o).map Prod.fst = AdversaryComp.run evalOp D o := by
  simp only [runTranscript, AdversaryComp.run, AdversaryComp.runWithState,
    ← OracleReduction.evalAdversaryState_eq_simulate, Dist.map_bind]
  apply congrArg (Dist.bind o.initialState)
  funext s₀
  exact runTranscriptState_fst evalOp o.queries D s₀

/-- Negating `D`'s output flips only the first component of `runTranscriptState`, leaving the
transcript distribution unchanged! -/
theorem runTranscriptState_map_not {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {S : Type} (queries : Comp.QueryImpl O (RandState S))
    (D : AdversaryComp Op O Bool) (s : S) :
    runTranscriptState evalOp queries (D.map Bool.not) s =
    (runTranscriptState evalOp queries D s).map (fun p => (!p.1, p.2)) := by
  induction D generalizing s with
  | pure b => rfl
  | call i k ih =>
    cases i with
    | op p => exact ih (evalOp p) s
    | rand rd =>
      simp only [Comp.map, Comp.call_bind, runTranscriptState, Dist.map_bind]
      apply congrArg (Dist.bind (RandSpec.toDist rd))
      funext x; exact ih x s
    | oracle q =>
      simp only [Comp.map, Comp.call_bind, runTranscriptState, Dist.map_bind, Dist.map_map]
      apply congrArg (Dist.bind (queries q s))
      funext ⟨a, s'⟩
      have h := ih a s'
      simp only [Comp.map] at h
      rw [h, Dist.map_map]

/-- Negating `D`'s output leaves the transcript marginal of `runTranscript` invariant. -/
theorem runTranscript_map_not {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (o : OracleImpl O) :
    runTranscript evalOp (D.map Bool.not) o =
    (runTranscript evalOp D o).map (fun p => (!p.1, p.2)) := by
  simp only [runTranscript, Dist.map_bind]
  apply congrArg (Dist.bind o.initialState)
  funext s₀
  exact runTranscriptState_map_not evalOp o.queries D s₀

/-- Probability over `D`'s internal randomness that `D`, when fed the answers in `τ`, issues the
exact queries in `τ` and outputs `b` (completely independent of the oracle!). -/
def advTranscriptProb {OpI I : Type} [DecidableEq I] {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) : AdversaryComp Op O Bool → Bool → Transcript O → Rat
  | .pure b₀, b, [] => if b₀ == b then 1 else 0
  | .pure _, _, _ :: _ => 0
  | .call (.op p) k, b, τ => advTranscriptProb evalOp (k (evalOp p)) b τ
  | .call (.rand rd) k, b, τ =>
    (RandSpec.toDist rd).expect fun x => advTranscriptProb evalOp (k x) b τ
  | .call (.oracle _) _, _, [] => 0
  | .call (.oracle q) k, b, ⟨q', a⟩ :: rest =>
    if h : q' = q then advTranscriptProb evalOp (k (h ▸ a)) b rest else 0

theorem advTranscriptProb_nonneg {OpI I : Type} [DecidableEq I]
    {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (b : Bool) (τ : Transcript O) :
    0 ≤ advTranscriptProb evalOp D b τ := by
  induction D generalizing τ with
  | pure b₀ =>
    cases τ with
    | nil => dsimp [advTranscriptProb]; split <;> grind
    | cons _ _ => dsimp [advTranscriptProb]; grind
  | call i k ih =>
    cases i with
    | op p => exact ih (evalOp p) τ
    | rand rd =>
      exact Dist.expect_nonneg (RandSpec.toDist rd) _ (fun x => ih x τ)
    | oracle q =>
      cases τ with
      | nil => dsimp [advTranscriptProb]; grind
      | cons hd rest =>
        rcases hd with ⟨q', a⟩
        dsimp only [advTranscriptProb]
        split
        · next h => exact ih (h ▸ a) rest
        · grind

/-- If `D` makes at most `q` oracle queries, then `advTranscriptProb evalOp D b τ = 0` for every
transcript `τ` of length strictly greater than `q`! -/
theorem advTranscriptProb_eq_zero_of_gt {OpI I : Type} [DecidableEq I]
    {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) {q : Nat} {D : AdversaryComp Op O Bool}
    (hD : AdversaryQueryLe (.ofNat q) D) (b : Bool) (τ : Transcript O) (hlen : q < τ.length) :
    advTranscriptProb evalOp D b τ = 0 := by
  induction q generalizing D τ with
  | zero =>
    induction D with
    | pure b₀ =>
      cases τ with
      | nil => simp at hlen
      | cons _ _ => rfl
    | call i k ih =>
      cases i with
      | oracle q₀ => exact False.elim (Comp.QueryLe.no_call_zero rfl hD)
      | op p => exact ih (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))
      | rand rd =>
        dsimp only [advTranscriptProb]
        have hz : (fun x : RandSpec rd => advTranscriptProb evalOp (k x) b τ) = fun _ => 0 := by
          funext x; exact ih x (Comp.QueryLe.inv_call_false rfl hD x)
        rw [hz, Dist.expect_const]
  | succ q' ihq =>
    induction D with
    | pure b₀ =>
      cases τ with
      | nil => simp at hlen
      | cons _ _ => rfl
    | call i k ih =>
      cases i with
      | op p => exact ih (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))
      | rand rd =>
        dsimp only [advTranscriptProb]
        have hz : (fun x : RandSpec rd => advTranscriptProb evalOp (k x) b τ) = fun _ => 0 := by
          funext x; exact ih x (Comp.QueryLe.inv_call_false rfl hD x)
        rw [hz, Dist.expect_const]
      | oracle q₀ =>
        cases τ with
        | nil => simp at hlen
        | cons hd rest =>
          rcases hd with ⟨qi, a⟩
          dsimp only [advTranscriptProb]
          split
          · next h =>
            have hlen' : q' < rest.length := by simp at hlen; omega
            exact ihq (Comp.QueryLe.inv_call_true rfl hD (h ▸ a)) rest hlen'
          · rfl

/-- Conditional **interpolation probability** from oracle state `s`: probability that `o`, starting
in state `s` and fed the queries of `τ` in order, returns the exact answers in `τ`. -/
def interpProbFrom {I : Type} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (o : OracleImpl O) (s : o.stateType) : Transcript O → Rat
  | [] => 1
  | ⟨q, a⟩ :: rest =>
    (o.queries q s).expect fun (a', s') =>
      if a' = a then interpProbFrom o s' rest else 0

/-- **Oracle Interpolation Probability** (`interpProb o τ`): probability over `o`'s initial state
and query randomness that `o` produces the exact answers in `τ` when queried with `τ`'s inputs. -/
def interpProb {I : Type} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (o : OracleImpl O) (τ : Transcript O) : Rat :=
  o.initialState.expect fun s₀ => interpProbFrom o s₀ τ

theorem interpProbFrom_nonneg {I : Type} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (o : OracleImpl O) (s : o.stateType) (τ : Transcript O) :
    0 ≤ interpProbFrom o s τ := by
  induction τ generalizing s with
  | nil => dsimp [interpProbFrom]; grind
  | cons hd rest ih =>
    rcases hd with ⟨q, a⟩
    refine Dist.expect_nonneg (o.queries q s) _ (fun ⟨a', s'⟩ => ?_)
    dsimp only
    split
    · exact ih s'
    · grind

private theorem dist_expect_const_mul {α : Type} (d : Dist α) (c : Rat) (f : α → Rat) :
    d.expect (fun x => c * f x) = c * d.expect f := by
  rcases d.isFiniteDist with ⟨entries, _, _, hexp⟩
  rw [hexp, hexp]
  unfold rawExpect
  have h : ∀ l : List (α × Rat),
      sumRat (l.map fun p => p.2 * (c * f p.1)) = c * sumRat (l.map fun p => p.2 * f p.1) := by
    intro l
    induction l with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, sumRat_cons, ih]; grind
  exact h entries

theorem interpProb_nonneg {I : Type} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (o : OracleImpl O) (τ : Transcript O) :
    0 ≤ interpProb o τ :=
  Dist.expect_nonneg o.initialState _ (fun s₀ => interpProbFrom_nonneg o s₀ τ)

/-- Point-mass probability of outcome `x` under a discrete distribution `d`. -/
def Dist.pointProb {α : Type} [DecidableEq α] (d : Dist α) (x : α) : Rat :=
  d.expect fun y => if y = x then 1 else 0

/-- **Fundamental Transcript Factorization Lemma (from state `s`)**:
for any (possibly randomized) adversary `D`, the probability that `runTranscriptState` outputs
`(b, τ)` factors cleanly as `advTranscriptProb D b τ * interpProbFrom o s τ`! -/
theorem prob_runTranscriptState_eq {OpI I : Type} [DecidableEq I]
    {Op : OracleSpec OpI} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (evalOp : OpEval Op) (o : OracleImpl O)
    (D : AdversaryComp Op O Bool) (s : o.stateType) (b : Bool) (τ : Transcript O) :
    (runTranscriptState evalOp o.queries D s).pointProb (b, τ) =
    advTranscriptProb evalOp D b τ * interpProbFrom o s τ := by
  induction D generalizing s τ with
  | pure b₀ =>
    cases τ with
    | nil =>
      simp only [Dist.pointProb, runTranscriptState, Dist.expect_pure, advTranscriptProb,
        interpProbFrom, Prod.mk.injEq, and_true]
      cases b₀ <;> cases b <;> simp <;> grind
    | cons hd rest =>
      simp only [Dist.pointProb, runTranscriptState, Dist.expect_pure, advTranscriptProb,
        Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte]
      grind
  | call i k ih =>
    cases i with
    | op p => exact ih (evalOp p) s τ
    | rand rd =>
      simp only [Dist.pointProb, runTranscriptState, Dist.expect_bind, advTranscriptProb]
      have hfn : (fun x : RandSpec rd => (runTranscriptState evalOp o.queries (k x) s).expect
            (fun y => if y = (b, τ) then 1 else 0)) =
          (fun x : RandSpec rd => advTranscriptProb evalOp (k x) b τ * interpProbFrom o s τ) := by
        funext x; exact ih x s τ
      rw [hfn]
      have hpull : (RandSpec.toDist rd).expect (fun x : RandSpec rd => advTranscriptProb evalOp (k x) b τ * interpProbFrom o s τ) =
          interpProbFrom o s τ * (RandSpec.toDist rd).expect (fun x : RandSpec rd => advTranscriptProb evalOp (k x) b τ) := by
        have hcomm : (fun x : RandSpec rd => advTranscriptProb evalOp (k x) b τ * interpProbFrom o s τ) =
            (fun x : RandSpec rd => interpProbFrom o s τ * advTranscriptProb evalOp (k x) b τ) := by
          funext x; grind
        rw [hcomm, dist_expect_const_mul]
      rw [hpull]; grind
    | oracle q =>
      cases τ with
      | nil =>
        simp only [Dist.pointProb, runTranscriptState, Dist.expect_bind, Dist.expect_map,
          advTranscriptProb, Prod.mk.injEq, reduceCtorEq, and_false, ↓reduceIte]
        have h0 : ∀ p : O q × o.stateType,
            (runTranscriptState evalOp o.queries (k p.1) p.2).expect (fun _ => (0 : Rat)) = 0 :=
          fun _ => Dist.expect_const _ 0
        simp only [h0, Dist.expect_const]
        grind
      | cons hd rest =>
        rcases hd with ⟨q', a⟩
        simp only [Dist.pointProb, runTranscriptState, Dist.expect_bind, Dist.expect_map,
          advTranscriptProb, interpProbFrom]
        by_cases hq : q' = q
        · subst hq
          simp only [↓reduceDIte]
          have hinner : ∀ p : O q' × o.stateType,
              (runTranscriptState evalOp o.queries (k p.1) p.2).expect
                (fun y => if (y.1, (⟨q', p.1⟩ : Σ x, O x) :: y.2) = (b, ⟨q', a⟩ :: rest) then 1 else 0) =
              advTranscriptProb evalOp (k a) b rest * (if p.1 = a then interpProbFrom o p.2 rest else 0) := by
            intro ⟨a', s'⟩
            by_cases ha : a' = a
            · subst ha
              simp only [↓reduceIte]
              have heqFn : (fun y : Bool × Transcript O =>
                  if (y.1, (⟨q', a'⟩ : Σ x, O x) :: y.2) = (b, ⟨q', a'⟩ :: rest) then (1 : Rat) else 0) =
                  (fun y => if y = (b, rest) then 1 else 0) := by
                funext ⟨b', r'⟩
                by_cases hbr : (b', r') = (b, rest)
                · rcases Prod.mk.inj hbr with ⟨rfl, rfl⟩; simp
                · have hne : (b', (⟨q', a'⟩ : Σ x, O x) :: r') ≠ (b, ⟨q', a'⟩ :: rest) := by
                    intro h; apply hbr
                    rcases Prod.mk.inj h with ⟨rfl, hr⟩
                    have := List.cons.inj hr
                    exact Prod.ext rfl this.2
                  simp [hbr, hne]
              rw [heqFn]
              exact ih a' s' rest
            · simp only [ha, ↓reduceIte]
              have hzFn : (fun y : Bool × Transcript O =>
                  if (y.1, (⟨q', a'⟩ : Σ x, O x) :: y.2) = (b, ⟨q', a⟩ :: rest) then (1 : Rat) else 0) =
                  fun _ => 0 := by
                funext ⟨b', r'⟩
                have hne : (b', (⟨q', a'⟩ : Σ x, O x) :: r') ≠ (b, ⟨q', a⟩ :: rest) := by
                  intro h
                  rcases Prod.mk.inj h with ⟨_, hr⟩
                  have hhd := (List.cons.inj hr).1
                  have haEq : a' = a := eq_of_heq (Sigma.mk.inj hhd).2
                  exact ha haEq
                simp [hne]
              rw [hzFn, Dist.expect_const]
              grind
          have hfnEq : (fun p : O q' × o.stateType =>
              (runTranscriptState evalOp o.queries (k p.1) p.2).expect
                (fun y => if (y.1, (⟨q', p.1⟩ : Σ x, O x) :: y.2) = (b, ⟨q', a⟩ :: rest) then 1 else 0)) =
              (fun p => advTranscriptProb evalOp (k a) b rest * (if p.1 = a then interpProbFrom o p.2 rest else 0)) := by
            funext p; exact hinner p
          rw [hfnEq, dist_expect_const_mul]
        · simp only [hq, ↓reduceDIte]
          have hzero : (fun p : O q × o.stateType =>
              (runTranscriptState evalOp o.queries (k p.1) p.2).expect
                (fun y => if (y.1, (⟨q, p.1⟩ : Σ x, O x) :: y.2) = (b, ⟨q', a⟩ :: rest) then 1 else 0)) =
              fun _ => 0 := by
            funext ⟨a', s'⟩
            have hzFn : (fun y : Bool × Transcript O =>
                if (y.1, (⟨q, a'⟩ : Σ x, O x) :: y.2) = (b, ⟨q', a⟩ :: rest) then (1 : Rat) else 0) =
                fun _ => 0 := by
              funext ⟨b', r'⟩
              have hne : (b', (⟨q, a'⟩ : Σ x, O x) :: r') ≠ (b, ⟨q', a⟩ :: rest) := by
                intro h
                rcases Prod.mk.inj h with ⟨_, hr⟩
                have hhd := (List.cons.inj hr).1
                exact hq (Sigma.mk.inj hhd).1.symm
              simp [hne]
            rw [hzFn, Dist.expect_const]
          rw [hzero, Dist.expect_const]
          grind

/-- **Fundamental Transcript Factorization Theorem**:
for any (possibly randomized) adversary `D` and oracle `o`,
`Pr[runTranscript evalOp D o = (b, τ)] = advTranscriptProb evalOp D b τ * interpProb o τ`! -/
theorem prob_runTranscript_eq {OpI I : Type} [DecidableEq I]
    {Op : OracleSpec OpI} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (evalOp : OpEval Op) (o : OracleImpl O)
    (D : AdversaryComp Op O Bool) (b : Bool) (τ : Transcript O) :
    (runTranscript evalOp D o).pointProb (b, τ) =
    advTranscriptProb evalOp D b τ * interpProb o τ := by
  simp only [Dist.pointProb, runTranscript, Dist.expect_bind, interpProb]
  have hfn : (fun s₀ => (runTranscriptState evalOp o.queries D s₀).expect
        (fun y => if y = (b, τ) then 1 else 0)) =
      (fun s₀ => advTranscriptProb evalOp D b τ * interpProbFrom o s₀ τ) := by
    funext s₀; exact prob_runTranscriptState_eq evalOp o D s₀ b τ
  rw [hfn, dist_expect_const_mul]

/-! ### Finite-Support Expectation Expansion Helper -/

/-- Deduplicate a list preserving membership (`Nodup`). -/
private def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as => if a ∈ as then dedupList as else a :: dedupList as

private theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} {l : List α} :
    x ∈ dedupList l ↔ x ∈ l := by
  induction l with
  | nil => simp [dedupList]
  | cons a as ih =>
    dsimp only [dedupList]
    split
    · next hmem =>
      rw [ih]
      constructor
      · intro hx; exact List.mem_cons_of_mem a hx
      · intro hx
        rcases List.mem_cons.mp hx with rfl | hrest
        · exact hmem
        · exact hrest
    · simp only [List.mem_cons, ih]

private theorem nodup_dedupList {α : Type} [DecidableEq α] (l : List α) :
    (dedupList l).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    dsimp only [dedupList]
    split
    · exact ih
    · next hnot =>
      exact List.nodup_cons.mpr ⟨fun hm => hnot (mem_dedupList.mp hm), ih⟩

/-- For any finite `Nodup` list `supp` containing the entire support of `d`,
`d.expect f = sumRat (supp.map fun x => d.pointProb x * f x)`. -/
private theorem dist_expect_eq_sumRat_pointProb {α : Type} [DecidableEq α]
    (d : Dist α) (supp : List α) (hnd : supp.Nodup)
    (hcov : ∃ entries : List (α × Rat),
      (∀ p ∈ entries, p.1 ∈ supp) ∧
      ∀ f : α → Rat, d.expect f = rawExpect entries f)
    (f : α → Rat) :
    d.expect f = sumRat (supp.map fun x => d.pointProb x * f x) := by
  rcases hcov with ⟨entries, hsub, hexp⟩
  rw [hexp f]
  have hpt : ∀ x : α, d.pointProb x = sumRat (entries.map fun p => p.2 * if p.1 = x then 1 else 0) :=
    fun x => hexp (fun y => if y = x then 1 else 0)
  have hR : sumRat (supp.map fun x => d.pointProb x * f x) =
      sumRat (supp.map fun x => sumRat (entries.map fun p => (p.2 * if p.1 = x then 1 else 0) * f x)) := by
    apply sumRat_congr
    intro x _
    rw [hpt x]
    have hmul : ∀ (l : List (α × Rat)) (c : Rat),
        sumRat (l.map fun p => p.2 * if p.1 = x then 1 else 0) * c =
        sumRat (l.map fun p => (p.2 * if p.1 = x then 1 else 0) * c) := by
      intro l c
      induction l with
      | nil => simp
      | cons a rest ih => simp only [List.map_cons, sumRat_cons, ← ih]; grind
    exact hmul entries (f x)
  rw [hR, sumRat_swap]
  unfold rawExpect
  apply sumRat_congr
  intro p hp
  have hmem : p.1 ∈ supp := hsub p hp
  have hsing : ∀ (l : List α), l.Nodup → p.1 ∈ l →
      sumRat (l.map fun x => (p.2 * if p.1 = x then 1 else 0) * f x) = p.2 * f p.1 := by
    intro l hndl hml
    induction l with
    | nil => cases hml
    | cons y ys ihl =>
      rcases List.nodup_cons.mp hndl with ⟨hynot, hndys⟩
      simp only [List.map_cons, sumRat_cons]
      by_cases hy : p.1 = y
      · subst hy
        have hzero : sumRat (ys.map fun x => (p.2 * if p.1 = x then 1 else 0) * f x) = 0 := by
          have hz : (ys.map fun x => (p.2 * if p.1 = x then 1 else 0) * f x) = ys.map fun _ => 0 := by
            apply List.map_congr_left
            intro z hz
            have hne : p.1 ≠ z := fun heq => hynot (heq ▸ hz)
            simp [hne]
          rw [hz, sumRat_map_const]; grind
        simp [hzero]; grind
      · have hmemys : p.1 ∈ ys := by
          rcases List.mem_cons.mp hml with h | h
          · exact absurd h hy
          · exact h
        simp [hy, ihl hndys hmemys]; grind
  exact (hsing supp hnd hmem).symm

/-! ### Patarin's H-Coefficients Theorem -/

/-- Specification structure for **Patarin's H-Coefficients Technique** between `oReal` and `oIdeal`
against `q`-query distinguishers. -/
structure HCoeffSpec {I : Type} [DecidableEq I] {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    (oReal oIdeal : OracleImpl O) (q : Nat) where
  /-- Predicate partitioning transcripts into bad (`true`) and good (`false`). -/
  isBad : Transcript O → Bool
  /-- Upper bound `ε₁ ≥ 0` on the probability of a bad transcript in the ideal world `oIdeal`. -/
  epsBad : Rat
  /-- Upper bound `ε₂ ≥ 0` on the relative interpolation deficit on good transcripts. -/
  epsRatio : Rat
  /-- Non-negativity of `epsRatio`. -/
  epsRatio_nonneg : 0 ≤ epsRatio
  /-- In the ideal world `oIdeal`, every `q`-query adversary triggers `isBad` with probability `≤ epsBad`. -/
  prob_bad_le : ∀ {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op)
    (D : AdversaryComp Op O Bool), AdversaryQueryLe (.ofNat q) D →
    Dist.probEvent (runTranscript evalOp D oIdeal) (fun p => isBad p.2) ≤ epsBad
  /-- On every good transcript `τ` of length `≤ q`, the real interpolation probability is at least
  `(1 - epsRatio)` times the ideal interpolation probability:
  `interpProb oIdeal τ - interpProb oReal τ ≤ epsRatio * interpProb oIdeal τ`. -/
  good_ratio_le : ∀ (τ : Transcript O),
    τ.length ≤ q → isBad τ = false →
    interpProb oIdeal τ - interpProb oReal τ ≤ epsRatio * interpProb oIdeal τ

/-- One-sided H-Coefficients bound: `Pr[D^{oIdeal} = true] - Pr[D^{oReal} = true] ≤ epsBad + epsRatio`. -/
private theorem hCoeff_oneSided {OpI I : Type} [DecidableEq I]
    {Op : OracleSpec OpI} {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    {oReal oIdeal : OracleImpl O} {q : Nat} (H : HCoeffSpec oReal oIdeal q)
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (hD : AdversaryQueryLe (.ofNat q) D) :
    Dist.probBool (AdversaryComp.run evalOp D oIdeal) -
    Dist.probBool (AdversaryComp.run evalOp D oReal) ≤
    H.epsBad + H.epsRatio := by
  let dIdeal := runTranscript evalOp D oIdeal
  let dReal  := runTranscript evalOp D oReal
  rcases dIdeal.isFiniteDist with ⟨eI, _, _, hexpI⟩
  rcases dReal.isFiniteDist with ⟨eR, _, _, hexpR⟩
  let supp := dedupList (eI.map Prod.fst ++ eR.map Prod.fst)
  have hnd : supp.Nodup := nodup_dedupList _
  have hcovI : ∃ entries : List ((Bool × Transcript O) × Rat),
      (∀ p ∈ entries, p.1 ∈ supp) ∧ ∀ f, dIdeal.expect f = rawExpect entries f :=
    ⟨eI, fun p hp => mem_dedupList.mpr (List.mem_append_left _ (List.mem_map.mpr ⟨p, hp, rfl⟩)), hexpI⟩
  have hcovR : ∃ entries : List ((Bool × Transcript O) × Rat),
      (∀ p ∈ entries, p.1 ∈ supp) ∧ ∀ f, dReal.expect f = rawExpect entries f :=
    ⟨eR, fun p hp => mem_dedupList.mpr (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩)), hexpR⟩
  have hPI : Dist.probBool (AdversaryComp.run evalOp D oIdeal) =
      sumRat (supp.map fun p => dIdeal.pointProb p * (if p.1 then 1 else 0)) := by
    rw [← runTranscript_fst evalOp D oIdeal]
    change (dIdeal.map Prod.fst).probBool = _
    rw [Dist.probBool, Dist.expect_map]
    exact dist_expect_eq_sumRat_pointProb dIdeal supp hnd hcovI _
  have hPR : Dist.probBool (AdversaryComp.run evalOp D oReal) =
      sumRat (supp.map fun p => dReal.pointProb p * (if p.1 then 1 else 0)) := by
    rw [← runTranscript_fst evalOp D oReal]
    change (dReal.map Prod.fst).probBool = _
    rw [Dist.probBool, Dist.expect_map]
    exact dist_expect_eq_sumRat_pointProb dReal supp hnd hcovR _
  have hBad : Dist.probEvent dIdeal (fun p => H.isBad p.2) =
      sumRat (supp.map fun p => dIdeal.pointProb p * (if H.isBad p.2 then 1 else 0)) := by
    rw [Dist.probEvent]
    exact dist_expect_eq_sumRat_pointProb dIdeal supp hnd hcovI _
  have hTot : (1 : Rat) = sumRat (supp.map fun p => dIdeal.pointProb p * 1) := by
    have h1 := dist_expect_eq_sumRat_pointProb dIdeal supp hnd hcovI (fun _ => 1)
    rw [Dist.expect_const] at h1
    exact h1
  rw [hPI, hPR, ← sumRat_map_sub]
  have hbound : sumRat (supp.map fun p =>
        dIdeal.pointProb p * (if p.1 then 1 else 0) - dReal.pointProb p * (if p.1 then 1 else 0)) ≤
      sumRat (supp.map fun p =>
        dIdeal.pointProb p * (if H.isBad p.2 then 1 else 0) + H.epsRatio * (dIdeal.pointProb p * 1)) := by
    apply sumRat_le_sumRat
    intro ⟨b, τ⟩ _
    have hIeq : dIdeal.pointProb (b, τ) = advTranscriptProb evalOp D b τ * interpProb oIdeal τ :=
      prob_runTranscript_eq evalOp oIdeal D b τ
    have hReq : dReal.pointProb (b, τ) = advTranscriptProb evalOp D b τ * interpProb oReal τ :=
      prob_runTranscript_eq evalOp oReal D b τ
    have hadvNN : 0 ≤ advTranscriptProb evalOp D b τ := advTranscriptProb_nonneg evalOp D b τ
    have hINN : 0 ≤ interpProb oIdeal τ := interpProb_nonneg oIdeal τ
    have hRNN : 0 ≤ interpProb oReal τ := interpProb_nonneg oReal τ
    have hpINN : 0 ≤ dIdeal.pointProb (b, τ) := by rw [hIeq]; exact Rat.mul_nonneg hadvNN hINN
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbadNN : 0 ≤ dIdeal.pointProb (false, τ) * (if H.isBad τ then 1 else 0) := by
        split
        · grind
        · grind
      have hratNN : 0 ≤ H.epsRatio * (dIdeal.pointProb (false, τ) * 1) :=
        Rat.mul_nonneg H.epsRatio_nonneg (by grind)
      grind
    | true =>
      simp only [↓reduceIte]
      by_cases hlen : τ.length ≤ q
      · cases hbad : H.isBad τ with
        | true =>
          simp only [↓reduceIte]
          have hpRNN : 0 ≤ dReal.pointProb (true, τ) := by rw [hReq]; exact Rat.mul_nonneg hadvNN hRNN
          have hratNN : 0 ≤ H.epsRatio * (dIdeal.pointProb (true, τ) * 1) :=
            Rat.mul_nonneg H.epsRatio_nonneg (by grind)
          grind
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hrat := H.good_ratio_le τ hlen hbad
          have hmul := Rat.mul_nonneg hadvNN (show 0 ≤ H.epsRatio * interpProb oIdeal τ -
              (interpProb oIdeal τ - interpProb oReal τ) by grind)
          rw [hIeq, hReq]
          grind
      · have hgt : q < τ.length := by omega
        have hz : advTranscriptProb evalOp D true τ = 0 :=
          advTranscriptProb_eq_zero_of_gt evalOp hD true τ hgt
        rw [hIeq, hReq, hz]
        have hzero0 : (0 : Rat) * interpProb oIdeal τ = 0 := by grind
        have hzero1 : (0 : Rat) * interpProb oReal τ = 0 := by grind
        rw [hzero0, hzero1]
        split <;> grind
  have hsplit : sumRat (supp.map fun p =>
        dIdeal.pointProb p * (if H.isBad p.2 then 1 else 0) + H.epsRatio * (dIdeal.pointProb p * 1)) =
      Dist.probEvent dIdeal (fun p => H.isBad p.2) + H.epsRatio := by
    rw [sumRat_map_add, ← hBad]
    have hmulSum : ∀ (l : List (Bool × Transcript O)),
        sumRat (l.map fun p => H.epsRatio * (dIdeal.pointProb p * 1)) =
        H.epsRatio * sumRat (l.map fun p => dIdeal.pointProb p * 1) := by
      intro l
      induction l with
      | nil => simp
      | cons a rest ih => simp only [List.map_cons, sumRat_cons, ih]; grind
    rw [hmulSum supp, ← hTot]
    grind
  have hbadLe := H.prob_bad_le evalOp D hD
  grind

/-- **Patarin's H-Coefficients Theorem (`obsClose_of_hCoeff`)**:
any `HCoeffSpec oReal oIdeal q` establishes `ObsClose oReal oIdeal (.ofNat q) (H.epsBad + H.epsRatio)`
against **ALL** (even randomized!) `q`-query distinguishers! -/
theorem obsClose_of_hCoeff {I : Type} [DecidableEq I]
    {O : OracleSpec I} [∀ q, DecidableEq (O q)]
    {oReal oIdeal : OracleImpl O} {q : Nat} (H : HCoeffSpec oReal oIdeal q) :
    ObsClose oReal oIdeal (.ofNat q) (H.epsBad + H.epsRatio) := by
  intro OpI Op evalOp D hD
  have h1 := hCoeff_oneSided H evalOp D hD
  have hDnot : AdversaryQueryLe (.ofNat q) (D.map Bool.not) := Comp.QueryLe.map Bool.not hD
  have h2 := hCoeff_oneSided H evalOp (D.map Bool.not) hDnot
  have hrunNot : ∀ o : OracleImpl O,
      Dist.probBool (AdversaryComp.run evalOp (D.map Bool.not) o) =
      1 - Dist.probBool (AdversaryComp.run evalOp D o) := fun o => by
    rw [← runTranscript_fst, ← runTranscript_fst, runTranscript_map_not, Dist.map_map]
    change Dist.probBool ((runTranscript evalOp D o).map (fun p => Bool.not p.1)) = _
    have hcomp : (runTranscript evalOp D o).map (fun p => Bool.not p.1) =
        ((runTranscript evalOp D o).map Prod.fst).map Bool.not := by
      rw [Dist.map_map]
    rw [hcomp, Dist.probBool_not]
  rw [hrunNot oIdeal, hrunNot oReal] at h2
  unfold unsignedAdvantage signedAdvantage
  rw [rat_abs_le_iff]
  grind

end ConstructiveReductions
