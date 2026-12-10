import ConstructiveReductions.Examples.Defs.PRF

/-!
# Pseudorandom Permutations (`PRP`), Ideal PRP Oracle, and PRP/PRF Switching Lemma

Defines:
- `Dist.uniformList`: exact uniform rational distribution over any non-empty finite `List α`.
- `idealPRPOracle α`: lazy random permutation oracle on any `[DecidableEq α] [ComputableSample α]`.
- `SecurePRP`: indistinguishability game comparing a block cipher `F : PRF Key α α` against `idealPRPOracle α`.
- **`prf_prp_switching`** (tight): proves `ObsClose (PRF.randomFunctionOracle α α) (idealPRPOracle α) (.ofNat q) (((q * (q - 1) / 2 : Nat) : Rat) / (card α : Rat))` via `IndexedStatisticalCoupling` (with zero side-condition on `q`!).
- **`prf_prp_switching_coarse`**: coarse uniform bound `(q : Rat) * ((q : Rat) / (card α : Rat))` for leaderboard comparison.
-/

namespace ConstructiveReductions.Examples

/-- Exact uniform rational distribution over a non-empty list `l`. -/
def Dist.uniformList {α : Type} (l : List α) (hl : 0 < l.length) : Dist α where
  expect f := sumRat (l.map f) / (l.length : Rat)
  isFiniteDist := by
    refine ⟨l.map (fun a => (a, (1 : Rat) / (l.length : Rat))), ?_, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨_, _, rfl⟩
      exact rat_div_nonneg (by grind) (rat_natCast_nonneg l.length)
    · simp only [List.map_map, Function.comp_def]
      rw [sumRat_map_const]
      exact rat_mul_one_div (rat_natCast_ne_zero hl)
    · intro f
      simp only [rawExpect, List.map_map, Function.comp_def]
      have h := sumRat_map_mul_left ((1 : Rat) / (l.length : Rat)) l f
      rw [h, Rat.div_def, Rat.div_def]
      grind

@[simp] theorem Dist.expect_uniformList {α : Type} (l : List α) (hl : 0 < l.length) (f : α → Rat) :
    (Dist.uniformList l hl).expect f = sumRat (l.map f) / (l.length : Rat) := rfl

/-- Full enumeration of a `ComputableSample α` type as a duplicate-free list. -/
def allSampleElems (α : Type) [s : ComputableSample α] : List α :=
  (List.finRange s.card).map s.decode

theorem allSampleElems_length (α : Type) [s : ComputableSample α] :
    (allSampleElems α).length = s.card := by
  simp [allSampleElems]

theorem allSampleElems_nodup (α : Type) [s : ComputableSample α] :
    (allSampleElems α).Nodup := by
  apply list_nodup_map (fun i j hij => by
    have := congrArg s.encode hij
    simpa [s.left_inv] using this) (List.nodup_finRange s.card)

theorem uniformDist_eq_uniformList (α : Type) [s : ComputableSample α] :
    ComputableSample.uniformDist α =
    Dist.uniformList (allSampleElems α) (by rw [allSampleElems_length]; exact s.card_pos) := by
  apply Dist.ext
  intro f
  simp only [ComputableSample.uniformDist, Dist.expect_map, Dist.expect_uniformFin,
    Dist.expect_uniformList, allSampleElems, List.map_map, Function.comp_def, List.length_map,
    List.length_finRange]

/-- Splitting `sumRat` across a Boolean predicate `p` on a list `l`. -/
private theorem sumRat_filter_split {α : Type} (l : List α) (p : α → Bool) (f : α → Rat) :
    sumRat (l.map f) =
    sumRat ((l.filter p).map f) + sumRat ((l.filter (fun x => !p x)).map f) := by
  induction l with
  | nil => simp only [List.filter_nil, List.map_nil, sumRat]; grind
  | cons a rest ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, List.map_cons, sumRat] <;> grind

/-- Length splits across a Boolean predicate `p` on `l`. -/
private theorem list_length_filter_split {α : Type} (l : List α) (p : α → Bool) :
    l.length = (l.filter p).length + (l.filter (fun x => !p x)).length := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    cases hp : p a <;> simp only [List.filter_cons, hp, Bool.not_false, Bool.not_true,
      ↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega

/-- Filtering a duplicate-free list for a single element yields length at most `1`. -/
private theorem filter_beq_length_le_one {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (u : α) :
    (l.filter (fun x => decide (x = u))).length ≤ 1 := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hndRest⟩
    by_cases heq : a = u
    · subst heq
      have hzero : rest.filter (fun x => decide (x = a)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [decide_eq_true_eq]
        intro hxa; subst hxa; exact hnotmem hx
      simp [hzero]
    · simp only [List.filter_cons, decide_eq_true_eq, heq, ↓reduceIte]
      exact ih hndRest

private theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  have hk : n = m + (n - m) := by omega
  rw [hk]
  have hcast : ((m + (n - m) : Nat) : Rat) = (m : Rat) + ((n - m : Nat) : Rat) := by grind
  rw [hcast]
  have hnn := rat_natCast_nonneg (n - m)
  grind

private theorem filter_or_length_le {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter (fun x => p x || q x)).length ≤ (l.filter p).length + (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [List.filter_cons, hp, hq, Bool.true_or, Bool.false_or, ↓reduceIte,
        Bool.false_eq_true, List.length_cons] <;> omega

/-- Filtering a duplicate-free list by membership in `used` yields length at most `used.length`. -/
theorem nodup_filter_mem_length_le {α : Type} [DecidableEq α]
    (l used : List α) (hnd : l.Nodup) :
    (l.filter (fun x => decide (x ∈ used))).length ≤ used.length := by
  induction used generalizing l with
  | nil => simp
  | cons u rest ih =>
    have hpred : (fun x : α => decide (x ∈ u :: rest)) =
        (fun x : α => decide (x = u) || decide (x ∈ rest)) := by
      funext x
      by_cases h1 : x = u <;> by_cases h2 : x ∈ rest <;> simp [h1, h2]
    rw [hpred]
    have hsplit := filter_or_length_le l (fun x => decide (x = u)) (fun x => decide (x ∈ rest))
    have h1 := filter_beq_length_le_one l hnd u
    have h2 := ih l hnd
    simp only [List.length_cons]
    omega

/-- **Lazy Ideal Random Permutation (`idealPRPOracle`)** on any finite type `α` with
`[DecidableEq α] [ComputableSample α]`: maintains a table of `(input, output)` pairs; on a fresh
input `x`, samples uniformly from the remaining unused outputs in `allSampleElems α`. -/
def idealPRPOracle (α : Type) [DecidableEq α] [ComputableSample α] :
    OracleImpl (PRFSpec α α) where
  stateType := RFTable α α
  initialState := Dist.pure []
  queries x tbl :=
    match RFTable.lookup tbl x with
    | some y => Dist.pure (y, tbl)
    | none =>
      let used := tbl.map Prod.snd
      let unused := (allSampleElems α).filter (fun y => !decide (y ∈ used))
      if h : 0 < unused.length then
        (Dist.uniformList unused h).map (fun y => (y, (x, y) :: tbl))
      else
        Dist.pure (x, tbl)

/-- **Secure PRP (`SecurePRP`)** indistinguishability game: compares a keyed permutation/cipher
`E : PRF Key α α` against the lazy ideal random permutation `idealPRPOracle α`. -/
def SecurePRP {Key α : Type} [DecidableEq α] [ComputableSample Key] [ComputableSample α]
    (E : PRF Key α α) : IndGame (PRFSpec α α) where
  left  := E.realOracle
  right := idealPRPOracle α

/-- Exact maximal coupling between `uniformDist α` and `Dist.uniformList unused hpos`,
failing with probability at most `used.length / card α`. -/
private def prfPrpStepCoupling {α : Type} [DecidableEq α] [s : ComputableSample α]
    (used : List α) (hpos : 0 < ((allSampleElems α).filter (fun y => !decide (y ∈ used))).length) :
    Dist (α × α) :=
  let unused := (allSampleElems α).filter (fun y => !decide (y ∈ used))
  (ComputableSample.uniformDist α).bind fun y₁ =>
    if y₁ ∈ used then
      (Dist.uniformList unused hpos).map fun y₂ => (y₁, y₂)
    else
      Dist.pure (y₁, y₁)

private theorem prfPrpStepCoupling_fst {α : Type} [DecidableEq α] [s : ComputableSample α]
    (used : List α) (hpos : 0 < ((allSampleElems α).filter (fun y => !decide (y ∈ used))).length) :
    (prfPrpStepCoupling used hpos).map Prod.fst = ComputableSample.uniformDist α := by
  unfold prfPrpStepCoupling
  rw [Dist.map_bind]
  have hfn : (fun y₁ : α => (if y₁ ∈ used then
        (Dist.uniformList ((allSampleElems α).filter (fun y => !decide (y ∈ used))) hpos).map fun y₂ => (y₁, y₂)
      else Dist.pure (y₁, y₁)).map Prod.fst) = (fun y₁ => Dist.pure y₁) := by
    funext y₁
    by_cases h : y₁ ∈ used
    · simp only [h, ↓reduceIte, Dist.map_map]
      exact dist_map_const _ y₁
    · simp only [h, ↓reduceIte, Dist.map_pure]
  rw [hfn, Dist.bind_pure]

private theorem prfPrpStepCoupling_snd {α : Type} [DecidableEq α] [s : ComputableSample α]
    (used : List α) (hpos : 0 < ((allSampleElems α).filter (fun y => !decide (y ∈ used))).length) :
    (prfPrpStepCoupling used hpos).map Prod.snd =
    Dist.uniformList ((allSampleElems α).filter (fun y => !decide (y ∈ used))) hpos := by
  apply Dist.ext
  intro f
  unfold prfPrpStepCoupling
  rw [Dist.expect_map, Dist.expect_bind, uniformDist_eq_uniformList, Dist.expect_uniformList]
  let all := allSampleElems α
  let inUsed := all.filter (fun y => decide (y ∈ used))
  let unused := all.filter (fun y => !decide (y ∈ used))
  have hsplit := sumRat_filter_split all (fun y => decide (y ∈ used))
    (fun y₁ => (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
      else Dist.pure (y₁, y₁)).expect (fun p => f p.2))
  have hIn : sumRat (inUsed.map fun y₁ =>
        (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
          else Dist.pure (y₁, y₁)).expect (fun p => f p.2)) =
      (inUsed.length : Rat) * (sumRat (unused.map f) / (unused.length : Rat)) := by
    have hcongr : sumRat (inUsed.map fun y₁ =>
          (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
            else Dist.pure (y₁, y₁)).expect (fun p => f p.2)) =
        sumRat (inUsed.map fun _ => sumRat (unused.map f) / (unused.length : Rat)) := by
      apply sumRat_congr
      intro y₁ hy₁
      have hmem : y₁ ∈ used := by
        have := (List.mem_filter.mp hy₁).2
        simpa using this
      simp only [hmem, ↓reduceIte, Dist.expect_map, Dist.expect_uniformList]
    rw [hcongr, sumRat_map_const]
  have hUn : sumRat (unused.map fun y₁ =>
        (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
          else Dist.pure (y₁, y₁)).expect (fun p => f p.2)) =
      sumRat (unused.map f) := by
    apply sumRat_congr
    intro y₁ hy₁
    have hnot : y₁ ∉ used := by
      have := (List.mem_filter.mp hy₁).2
      simpa using this
    simp only [hnot, ↓reduceIte, Dist.expect_pure]
  have hlen := list_length_filter_split all (fun y => decide (y ∈ used))
  have hNne : (all.length : Rat) ≠ 0 := rat_natCast_ne_zero (by rw [allSampleElems_length]; exact s.card_pos)
  have hUne : (unused.length : Rat) ≠ 0 := rat_natCast_ne_zero hpos
  have hcast : (all.length : Rat) = (inUsed.length : Rat) + (unused.length : Rat) := by
    rw [hlen]
    grind
  change sumRat (all.map _) / (all.length : Rat) = sumRat (unused.map f) / (unused.length : Rat)
  rw [hsplit, hIn, hUn]
  have hnum : (inUsed.length : Rat) * (sumRat (unused.map f) / (unused.length : Rat)) + sumRat (unused.map f) =
      (all.length : Rat) * (sumRat (unused.map f) / (unused.length : Rat)) := by
    have hcancel : (unused.length : Rat) * (sumRat (unused.map f) / (unused.length : Rat)) = sumRat (unused.map f) :=
      rat_mul_div_cancel hUne
    rw [hcast, Rat.add_mul, hcancel]
  rw [hnum, Rat.mul_comm, Rat.div_def, Rat.mul_assoc, Rat.mul_inv_cancel _ hNne, Rat.mul_one]

/-- **Tight PRP/PRF Switching Lemma (`prf_prp_switching`)**:
For ANY finite type `α` and ANY query count `q : Nat` (no precondition `q ≤ card α` needed!):
`ObsClose (PRF.randomFunctionOracle α α) (idealPRPOracle α) (.ofNat q) (((q * (q - 1) / 2 : Nat) : Rat) / (card α : Rat))`! -/
theorem prf_prp_switching (α : Type) [DecidableEq α] [s : ComputableSample α] (q : Nat) :
    ObsClose (PRF.randomFunctionOracle α α) (idealPRPOracle α)
      (.ofNat q) ((((q * (q - 1)) / 2 : Nat) : Rat) / (s.card : Rat)) := by
  let C : IndexedStatisticalCoupling (PRF.randomFunctionOracle α α) (idealPRPOracle α) :=
    { good := fun k (tbl₁ : RFTable α α) (tbl₂ : RFTable α α) => decide (tbl₁ = tbl₂ ∧ tbl₁.length ≤ k)
      init := Dist.pure ([], [])
      init_fst := rfl
      init_snd := rfl
      init_err := 0
      init_good := by simp [Dist.probEvent]
      step := fun x (tbl₁ : RFTable α α) (tbl₂ : RFTable α α) =>
        if h : tbl₁ = tbl₂ then
          match RFTable.lookup tbl₁ x with
          | some y => Dist.pure ((y, tbl₁), (y, tbl₂))
          | none =>
            let used := tbl₁.map Prod.snd
            let unused := (allSampleElems α).filter (fun y => !decide (y ∈ used))
            if hpos : 0 < unused.length then
              (prfPrpStepCoupling used hpos).map (fun p => ((p.1, (x, p.1) :: tbl₁), (p.2, (x, p.2) :: tbl₂)))
            else
              (ComputableSample.uniformDist α).map (fun y => ((y, (x, y) :: tbl₁), (x, tbl₂)))
        else
          ((PRF.randomFunctionOracle α α).queries x tbl₁).bind fun r₁ =>
          ((idealPRPOracle α).queries x tbl₂).map fun r₂ => (r₁, r₂)
      step_fst := fun x tbl₁ tbl₂ => by
        dsimp only [PRF.randomFunctionOracle, idealPRPOracle] at tbl₁ tbl₂ ⊢
        by_cases h : tbl₁ = tbl₂
        · subst h
          simp only [↓reduceDIte]
          cases hlk : RFTable.lookup tbl₁ x with
          | some y => rfl
          | none =>
            dsimp only
            split
            · next hpos =>
              rw [Dist.map_map, ← prfPrpStepCoupling_fst (tbl₁.map Prod.snd) hpos, Dist.map_map]
            · simp [Dist.map_map]
        · simp only [h, ↓reduceDIte, Dist.map_bind, Dist.map_map]
          have hfn : (fun a : α × RFTable α α =>
              Dist.map (fun _ => a) ((idealPRPOracle α).queries x tbl₂)) =
              (fun a => Dist.pure a) := by
            funext a; exact dist_map_const _ a
          dsimp only [idealPRPOracle] at hfn
          rw [hfn, Dist.bind_pure]
      step_snd := fun x tbl₁ tbl₂ => by
        dsimp only [PRF.randomFunctionOracle, idealPRPOracle] at tbl₁ tbl₂ ⊢
        by_cases h : tbl₁ = tbl₂
        · subst h
          simp only [↓reduceDIte]
          cases hlk : RFTable.lookup tbl₁ x with
          | some y => rfl
          | none =>
            dsimp only
            split
            · next hpos =>
              rw [Dist.map_map, ← prfPrpStepCoupling_snd (tbl₁.map Prod.snd) hpos, Dist.map_map]
            · rw [Dist.map_map]; exact dist_map_const _ (x, tbl₁)
        · simp only [h, ↓reduceDIte, Dist.map_bind, Dist.map_map]
          have hfn : (fun _ : α × RFTable α α =>
              Dist.map (fun r₂ => r₂) ((idealPRPOracle α).queries x tbl₂)) =
              (fun _ => (idealPRPOracle α).queries x tbl₂) := by
            funext _; exact Dist.map_id _
          dsimp only [idealPRPOracle] at hfn
          rw [hfn, Dist.bind_const]
      step_err := fun k => (k : Rat) * ((1 : Rat) / (s.card : Rat))
      step_err_nonneg := fun k =>
        Rat.mul_nonneg (rat_natCast_nonneg k) (rat_div_nonneg (by grind) (rat_natCast_nonneg s.card))
      step_good := fun k x tbl₁ tbl₂ hgood f hf0 hf1 hfzero => by
        dsimp only [PRF.randomFunctionOracle, idealPRPOracle] at tbl₁ tbl₂ hgood f hf0 hf1 hfzero ⊢
        simp only [decide_eq_true_eq] at hgood
        rcases hgood with ⟨rfl, hlen⟩
        simp only [↓reduceDIte]
        cases hlk : RFTable.lookup tbl₁ x with
        | some y =>
          rw [Dist.expect_pure]
          have hz := hfzero ((y, tbl₁), (y, tbl₁)) rfl (by simp only [decide_eq_true_eq, true_and]; omega)
          rw [hz]
          exact Rat.mul_nonneg (rat_natCast_nonneg k) (rat_div_nonneg (by grind) (rat_natCast_nonneg s.card))
        | none =>
          dsimp only
          let used := tbl₁.map Prod.snd
          let all := allSampleElems α
          let inUsed := all.filter (fun y => decide (y ∈ used))
          let unused := all.filter (fun y => !decide (y ∈ used))
          split
          · next hpos =>
            rw [Dist.expect_map]
            unfold prfPrpStepCoupling
            rw [Dist.expect_bind, uniformDist_eq_uniformList, Dist.expect_uniformList]
            have hsplit := sumRat_filter_split all (fun y => decide (y ∈ used))
              (fun y₁ => (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
                else Dist.pure (y₁, y₁)).expect (fun p => f ((p.1, (x, p.1) :: tbl₁), (p.2, (x, p.2) :: tbl₁))))
            have hUn0 : sumRat (unused.map fun y₁ =>
                  (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
                    else Dist.pure (y₁, y₁)).expect (fun p => f ((p.1, (x, p.1) :: tbl₁), (p.2, (x, p.2) :: tbl₁)))) = 0 := by
              have hcongr : sumRat (unused.map fun y₁ =>
                    (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
                      else Dist.pure (y₁, y₁)).expect (fun p => f ((p.1, (x, p.1) :: tbl₁), (p.2, (x, p.2) :: tbl₁)))) =
                  sumRat (unused.map fun _ => (0 : Rat)) := by
                apply sumRat_congr
                intro y₁ hy₁
                have hnot : y₁ ∉ used := by
                  have := (List.mem_filter.mp hy₁).2
                  simpa using this
                simp only [hnot, ↓reduceIte, Dist.expect_pure]
                exact hfzero _ rfl (by simp only [decide_eq_true_eq, true_and, List.length_cons]; omega)
              rw [hcongr, sumRat_map_const]; grind
            let term : α → Rat := fun y₁ =>
              (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂))
                else Dist.pure (y₁, y₁)).expect (fun p => f ((p.1, (x, p.1) :: tbl₁), (p.2, (x, p.2) :: tbl₁)))
            have hInLe : sumRat (inUsed.map term) ≤ (inUsed.length : Rat) := by
              have hle := sumRat_le_sumRat inUsed term (fun _ => (1 : Rat)) (fun y₁ _ => by
                dsimp only [term]
                rw [← Dist.expect_const (if y₁ ∈ used then (Dist.uniformList unused hpos).map (fun y₂ => (y₁, y₂)) else Dist.pure (y₁, y₁)) (1 : Rat)]
                exact Dist.expect_mono _ _ _ (fun p => hf1 _))
              rw [sumRat_map_const] at hle
              grind
            have hlenIn : inUsed.length ≤ k := by
              dsimp only [inUsed]
              have h1 := nodup_filter_mem_length_le all used (allSampleElems_nodup α)
              have h2 : used.length = tbl₁.length := List.length_map _
              omega
            have hlenRat : (inUsed.length : Rat) ≤ (k : Rat) := rat_natCast_le hlenIn
            have hcardLen : (all.length : Rat) = (s.card : Rat) := by
              rw [allSampleElems_length]
            change sumRat (all.map term) / (all.length : Rat) ≤ _
            rw [hsplit, hUn0, hcardLen]
            have hinv : 0 ≤ ((s.card : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg s.card)
            rw [Rat.div_def, Rat.div_def]
            have hdiff : 0 ≤ ((k : Rat) - (inUsed.length : Rat)) * ((s.card : Rat))⁻¹ :=
              Rat.mul_nonneg (by grind) hinv
            have hsum_le : sumRat (inUsed.map term) * ((s.card : Rat))⁻¹ ≤
                (inUsed.length : Rat) * ((s.card : Rat))⁻¹ := by
              have hd := Rat.mul_nonneg (show 0 ≤ (inUsed.length : Rat) - sumRat (inUsed.map term) by grind) hinv
              grind
            grind
          · next hnotpos =>
            -- `unused.length = 0`, hence `s.card ≤ used.length ≤ k`, so `1 ≤ k / s.card`!
            have hge : s.card ≤ k := by
              have h1 := list_length_filter_split all (fun y => decide (y ∈ used))
              have h2 := nodup_filter_mem_length_le all used (allSampleElems_nodup α)
              have h3 : all.length = s.card := allSampleElems_length α
              have h4 : used.length = tbl₁.length := List.length_map _
              have h0 : (all.filter (fun y => !decide (y ∈ used))).length = 0 := by
                dsimp only [all, used]
                omega
              omega
            have hexp1 : ((ComputableSample.uniformDist α).map
                (fun y => ((y, (x, y) :: tbl₁), (x, tbl₁)))).expect f ≤ 1 := by
              rw [← Dist.expect_const ((ComputableSample.uniformDist α).map (fun y => ((y, (x, y) :: tbl₁), (x, tbl₁)))) (1 : Rat)]
              exact Dist.expect_mono _ f (fun _ => (1 : Rat)) hf1
            have hone_le : (1 : Rat) ≤ (k : Rat) * ((1 : Rat) / (s.card : Rat)) := by
              have hne : (s.card : Rat) ≠ 0 := rat_natCast_ne_zero s.card_pos
              have hinv : 0 ≤ ((s.card : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg s.card)
              have hgeR : (s.card : Rat) ≤ (k : Rat) := rat_natCast_le hge
              have hmul : 0 ≤ ((k : Rat) - (s.card : Rat)) * ((s.card : Rat))⁻¹ :=
                Rat.mul_nonneg (by grind) hinv
              have h1 : (s.card : Rat) * ((s.card : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ hne
              rw [Rat.div_def]
              grind
            grind }
  intro OpI Op evalOp D hD
  have h := obsClose_of_indexedStatisticalCoupling C q evalOp D hD
  dsimp only [C] at h
  rw [sumStepErr_linear, Rat.zero_add] at h
  have hrw : (((q * (q - 1) / 2 : Nat) : Rat)) * ((1 : Rat) / (s.card : Rat)) =
      (((q * (q - 1) / 2 : Nat) : Rat)) / (s.card : Rat) := by
    rw [Rat.div_def, Rat.div_def]; grind
  rw [hrw] at h
  exact h

/-- **Coarse PRP/PRF Switching Lemma (`prf_prp_switching_coarse`)**:
Weakened bound `(q * q : Nat) / card α` (for leaderboard comparison against tight `q(q-1)/(2·card α)`). -/
theorem prf_prp_switching_coarse (α : Type) [DecidableEq α] [s : ComputableSample α] (q : Nat) :
    ObsClose (PRF.randomFunctionOracle α α) (idealPRPOracle α)
      (.ofNat q) (((q * q : Nat) : Rat) / (s.card : Rat)) := by
  apply ObsClose.mono_delta (prf_prp_switching α q)
  have hnat : q * (q - 1) / 2 ≤ q * q := by
    have h1 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    omega
  have hleR : ((q * (q - 1) / 2 : Nat) : Rat) ≤ ((q * q : Nat) : Rat) := rat_natCast_le hnat
  have hinv : 0 ≤ ((s.card : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg s.card)
  rw [Rat.div_def, Rat.div_def]
  have hd := Rat.mul_nonneg (show 0 ≤ ((q * q : Nat) : Rat) - ((q * (q - 1) / 2 : Nat) : Rat) by grind) hinv
  grind

end ConstructiveReductions.Examples
