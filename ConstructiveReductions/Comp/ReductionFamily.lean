import ConstructiveReductions.Comp.Reduction

/-!
# Computable Reduction Families & Choice-Free Hybrid Combiners (`ReductionFamily`)

Replaces Hopscotch's `noncomputable` list-based `reduction_combiner_list` (which relied on
`Classical.choice` and $O(\ell)$ runtime list flattening) with structured computable trees:
- `ReductionFamily Op O₁ O₂`: indexed family of `OrientedReduction`s with computable selection.
- `WinReductionFamily Op O₁ O₂ Out₁ Out₂`: analogous indexed family of `WinReduction`s.
- **Zero `Classical.choice`**: when lifting branch `idx`'s query handler into the combined sigma
  state `(idx : Fin weight) × stateType idx`, the already-read state `st` serves as the fallback
  for the unreachable `idx' ≠ idx` branch.
-/

namespace ConstructiveReductions

/-- Computable indexed family of oriented indistinguishability reductions targeting `O₁`. -/
inductive ReductionFamily {OpI : Type} (Op : OracleSpec OpI) :
    {I₁ I₂ : Type} → OracleSpec I₁ → OracleSpec I₂ → Type 1 where
  /-- Empty family (weight `0`). -/
  | empty {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} :
      ReductionFamily Op O₁ O₂
  /-- Singleton family wrapping one `OrientedReduction` (weight `1`). -/
  | single {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
      (r : OrientedReduction Op O₁ O₂) : ReductionFamily Op O₁ O₂
  /-- Disjoint concatenation of two families (weight `f₁.weight + f₂.weight`). -/
  | append {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
      (f₁ f₂ : ReductionFamily Op O₁ O₂) : ReductionFamily Op O₁ O₂
  /-- Indexed family over `Fin n` (for arbitrary-depth hybrid arguments). -/
  | family {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
      (n : Nat) (f : Fin n → ReductionFamily Op O₁ O₂) : ReductionFamily Op O₁ O₂
  /-- Negate the output orientation bit of every reduction in `f`. -/
  | flip {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
      (f : ReductionFamily Op O₁ O₂) : ReductionFamily Op O₁ O₂
  /-- Pre-compose every reduction in `inner` with an outer `OracleReduction`. -/
  | precompose {I₁ I₂ I₃ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
      (outer : OracleReduction Op O₂ O₃) (inner : ReductionFamily Op O₁ O₂) : ReductionFamily Op O₁ O₃

namespace ReductionFamily

/-- Sum of `Nat`s over `Fin n` (computable). -/
def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _     => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f (Fin.last n)

/-- Total integer weight (number of elementary reductions) in a `ReductionFamily`. -/
def weight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} :
    ReductionFamily Op O₁ O₂ → Nat
  | .empty        => 0
  | .single _     => 1
  | .append f₁ f₂ => f₁.weight + f₂.weight
  | .family n f   => sumFinNat n (fun i => (f i).weight)
  | .flip f       => f.weight
  | .precompose _ f    => f.weight

/-- Locate which `(i : Fin n, j : Fin (g i))` corresponds to a flat index `idx < sumFinNat n g`. -/
def splitFinNat : (n : Nat) → (g : Fin n → Nat) → (idx : Fin (sumFinNat n g)) →
    Σ i : Fin n, Fin (g i)
  | 0, _, idx => Fin.elim0 idx
  | n + 1, g, idx =>
    let prefixSum := sumFinNat n (fun i => g i.castSucc)
    if h : idx.val < prefixSum then
      let ⟨i, j⟩ := splitFinNat n (fun i => g i.castSucc) ⟨idx.val, h⟩
      ⟨i.castSucc, j⟩
    else
      ⟨Fin.last n, ⟨idx.val - prefixSum, by
        have hlt := idx.isLt
        simp only [sumFinNat] at hlt
        omega⟩⟩

/-- Embedding inverse to `splitFinNat`. -/
def embedFinNat : (n : Nat) → (g : Fin n → Nat) → (i : Fin n) → Fin (g i) → Fin (sumFinNat n g)
  | 0, _, i, _ => Fin.elim0 i
  | m + 1, g, i, j =>
    if hi : i.val < m then
      have heq : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
      let r := embedFinNat m (fun x => g x.castSucc) ⟨i.val, hi⟩ (Fin.cast (congrArg g heq.symm) j)
      ⟨r.val, by simp only [sumFinNat]; have := r.isLt; omega⟩
    else
      have hie : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      ⟨sumFinNat m (fun x => g x.castSucc) + j.val, by
        simp only [sumFinNat]
        have hj : j.val < g (Fin.last m) := hie ▸ j.isLt
        omega⟩

/-- `splitFinNat` is left-inverse to `embedFinNat`. -/
theorem splitFinNat_embedFinNat (n : Nat) (g : Fin n → Nat) (i : Fin n) (j : Fin (g i)) :
    splitFinNat n g (embedFinNat n g i j) = ⟨i, j⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [embedFinNat]
    split
    · next hi =>
      let i' : Fin m := ⟨i.val, hi⟩
      have hieq : i'.castSucc = i := Fin.ext rfl
      let j' : Fin (g i'.castSucc) := Fin.cast (congrArg g hieq.symm) j
      let r := embedFinNat m (fun x => g x.castSucc) i' j'
      have hlt : r.val < sumFinNat m (fun x => g x.castSucc) := r.isLt
      have hih := ih (fun x => g x.castSucc) i' j'
      change (if h : r.val < sumFinNat m (fun x => g x.castSucc) then
        let p := splitFinNat m (fun x => g x.castSucc) ⟨r.val, h⟩
        (⟨p.1.castSucc, p.2⟩ : Σ x : Fin (m + 1), Fin (g x))
        else _) = ⟨i, j⟩
      simp only [hlt, ↓reduceDIte]
      have hfin : (⟨r.val, hlt⟩ : Fin (sumFinNat m (fun x => g x.castSucc))) = r := Fin.ext rfl
      rw [hfin, hih]
      dsimp only
      cases i with | mk iv ilt =>
      rfl
    · next hi =>
      have hie : i = Fin.last m := Fin.ext (by have := i.isLt; simp [Fin.last]; omega)
      subst hie
      have hnlt : ¬ (sumFinNat m (fun x => g x.castSucc) + j.val < sumFinNat m (fun x => g x.castSucc)) := by omega
      change (if h : sumFinNat m (fun x => g x.castSucc) + j.val < sumFinNat m (fun x => g x.castSucc) then
        _
        else (⟨Fin.last m, ⟨sumFinNat m (fun x => g x.castSucc) + j.val - sumFinNat m (fun x => g x.castSucc), _⟩⟩ :
          Σ x : Fin (m + 1), Fin (g x))) = ⟨Fin.last m, j⟩
      simp only [hnlt, ↓reduceDIte]
      congr 1
      apply Fin.ext
      dsimp
      omega

/-- Key algebraic lemma: `sumFinNat` splits sums over `Fin (sumFinNat n g)` cleanly
into an iterated sum over `i : Fin n` and `j : Fin (g i)`. -/
theorem sumRat_splitFinNat (n : Nat) (g : Fin n → Nat) (f : Fin (sumFinNat n g) → Rat) :
    sumRat ((List.finRange (sumFinNat n g)).map f) =
    sumRat ((List.finRange n).map fun i =>
      sumRat ((List.finRange (g i)).map fun j => f (embedFinNat n g i j))) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    let pref := sumFinNat m (fun x => g x.castSucc)
    let last := g (Fin.last m)
    have hsumDef : sumFinNat (m + 1) g = pref + last := rfl
    have hsplit : sumRat ((List.finRange (pref + last)).map f) =
        sumRat ((List.finRange pref).map fun k => f ⟨k.val, by rw [hsumDef]; omega⟩) +
        sumRat ((List.finRange last).map fun j => f ⟨pref + j.val, by rw [hsumDef]; omega⟩) := by
      have hperm : (List.finRange (pref + last)).Perm
          ((List.finRange pref).map (fun k => (⟨k.val, by omega⟩ : Fin (pref + last))) ++
           (List.finRange last).map (fun j => (⟨pref + j.val, by omega⟩ : Fin (pref + last)))) := by
        have hndR : ((List.finRange pref).map (fun k => (⟨k.val, by omega⟩ : Fin (pref + last))) ++
            (List.finRange last).map (fun j => (⟨pref + j.val, by omega⟩ : Fin (pref + last)))).Nodup := by
          refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
          · exact list_nodup_map (fun a b h => Fin.ext (by injection h)) (List.nodup_finRange pref)
          · exact list_nodup_map
              (fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
              (List.nodup_finRange last)
          · intro x hx y hy hEq
            subst hEq
            rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
            rcases List.mem_map.mp hy with ⟨b, _, hEq'⟩
            have := congrArg Fin.val hEq'; dsimp at this; omega
        rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) hndR]
        intro k
        simp only [List.mem_finRange, List.mem_append, List.mem_map, true_and, true_iff]
        by_cases hk : k.val < pref
        · left; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
        · right; exact ⟨⟨k.val - pref, by omega⟩, Fin.ext (by dsimp; omega)⟩
      have hs := Dist.sumRat_perm (hperm.map (fun k : Fin (pref + last) => f k))
      rw [List.map_append, sumRat_append, List.map_map, List.map_map] at hs
      exact hs
    have hfinLast : List.finRange (m + 1) =
        (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last (n := m)
    change sumRat ((List.finRange (pref + last)).map f) = _
    rw [hsplit, hfinLast, List.map_append, sumRat_append, List.map_map, Function.comp_def]
    simp only [List.map_singleton, sumRat_cons, sumRat_nil]
    have hzero : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [hzero]
    congr 1
    · rw [ih (fun x => g x.castSucc) (fun k => f ⟨k.val, by rw [hsumDef]; omega⟩)]
      apply sumRat_congr
      intro i _
      apply sumRat_congr
      intro j _
      congr 1
      apply Fin.ext
      simp only [embedFinNat, Fin.val_castSucc, i.isLt, ↓reduceDIte]
      rfl
    · apply sumRat_congr
      intro j _
      congr 1
      apply Fin.ext
      simp only [embedFinNat, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
      rfl

/-- Expected value of `h ∘ splitFinNat` summed over `Fin (sumFinNat n g)` equals the
double sum over `i : Fin n` and `j : Fin (g i)`. -/
theorem sumRat_family (n : Nat) (g : Fin n → Nat) (h : (i : Fin n) → Fin (g i) → Rat) :
    sumRat ((List.finRange (sumFinNat n g)).map fun idx =>
      let p := splitFinNat n g idx; h p.1 p.2) =
    sumRat ((List.finRange n).map fun i => sumRat ((List.finRange (g i)).map fun j => h i j)) := by
  rw [sumRat_splitFinNat n g (fun idx => let p := splitFinNat n g idx; h p.1 p.2)]
  apply sumRat_congr
  intro i _
  apply sumRat_congr
  intro j _
  dsimp only
  rw [splitFinNat_embedFinNat n g i j]

/-- Select the `idx`-th elementary `OrientedReduction` from a `ReductionFamily` (100% computable). -/
def select {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} :
    (rf : ReductionFamily Op O₁ O₂) → Fin rf.weight → OrientedReduction Op O₁ O₂
  | .empty, idx => Fin.elim0 idx
  | .single r, _ => r
  | .append f₁ f₂, idx =>
    if h : idx.val < f₁.weight then
      f₁.select ⟨idx.val, h⟩
    else
      f₂.select ⟨idx.val - f₁.weight, by have := idx.isLt; simp only [weight] at this; omega⟩
  | .family n f, idx =>
    let ⟨i, j⟩ := splitFinNat n (fun i => (f i).weight) idx
    (f i).select j
  | .flip f, idx => (f.select idx).negate
  | .precompose outer f, idx => (f.select idx).composeOuter outer

/-- Sigma state for a combined reduction family: stores the sampled index and its branch state. -/
abbrev CombinedState {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (rf : ReductionFamily Op O₁ O₂) : Type :=
  Σ idx : Fin rf.weight, (rf.select idx).red.stateType

/-- **Choice-free computable combiner**: compiles any non-empty `ReductionFamily` into a single
executable `WinReduction Op O₁ O₂ Bool Bool` that samples `idx ← uniformFin rf.weight` once at
initialization and runs `(rf.select idx)` for all queries (applying `(rf.select idx).flip` at the end).
Uses **zero `Classical.choice`**. -/
def combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (rf : ReductionFamily Op O₁ O₂) (hw : 0 < rf.weight) :
    WinReduction Op O₁ O₂ Bool Bool where
  red := {
    stateType := CombinedState rf
    initialState :=
      Comp.call (AdversaryEffect.rand (RandOp.uniformFin rf.weight hw)) fun idx =>
        ((rf.select idx).red.initialState).bind fun st =>
          Comp.pure ⟨idx, st⟩
    queries q :=
      Comp.call ReductionEffect.getState fun p =>
        OracleReduction.mapState
          (fun s => (⟨p.1, s⟩ : CombinedState rf))
          (fun p' => if h : p'.1 = p.1 then h ▸ p'.2 else p.2)
          ((rf.select p.1).red.queries q)
  }
  finalize b st := Comp.pure (if (rf.select st.1).flip then !b else b)

/-- Syntactic characterization of `combine`: applying `rf.combine hw` to a distinguisher `D`
equals sampling `idx ← uniformFin rf.weight hw` up front and running `(rf.select idx).applyToAdversary D`. -/
theorem combine_applyToAdversary_eq {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (rf : ReductionFamily Op O₁ O₂) (hw : 0 < rf.weight) (D : AdversaryComp Op O₂ Bool) :
    (rf.combine hw).applyToAdversary D =
      Comp.call (AdversaryEffect.rand (RandOp.uniformFin rf.weight hw)) (fun idx => (rf.select idx).applyToAdversary D) := by
  have hinner : ∀ (c : AdversaryComp Op O₂ Bool) (idx : Fin rf.weight) (st : (rf.select idx).red.stateType),
      OracleReduction.lowerState ((rf.combine hw).red.liftAdversary c) ⟨idx, st⟩ =
      (OracleReduction.lowerState ((rf.select idx).red.liftAdversary c) st).map
        (fun p => (p.1, (⟨idx, p.2⟩ : CombinedState rf))) := by
    intro c
    induction c with
    | pure a => intro _ _; rfl
    | call q k ih =>
      intro idx st
      cases q with
      | oracle q₂ =>
        simp only [OracleReduction.liftAdversary, combine, Comp.call_bind,
          OracleReduction.lowerState, OracleReduction.lowerState_bind]
        rw [OracleReduction.lowerState_mapState
          (fun s => (⟨idx, s⟩ : CombinedState rf))
          (fun p' => if h : p'.1 = idx then h ▸ p'.2 else st)
          (fun s => by simp)
          ((rf.select idx).red.queries q₂) st]
        simp only [Comp.map, Comp.bind_assoc, Comp.pure_bind]
        congr 1; funext p
        exact ih p.1 idx p.2
      | rand rd =>
        simp only [OracleReduction.liftAdversary, OracleReduction.lowerState, Comp.map_call]
        congr 1; funext x; exact ih x idx st
      | op p =>
        simp only [OracleReduction.liftAdversary, OracleReduction.lowerState, Comp.map_call]
        congr 1; funext y; exact ih y idx st
  unfold WinReduction.applyToAdversary OracleReduction.applyToAdversaryWithState
  rw [Comp.bind_assoc]
  change Comp.call (AdversaryEffect.rand (RandOp.uniformFin rf.weight hw)) (fun idx : Fin rf.weight =>
      (((rf.select idx).red.initialState).bind fun st => (Comp.pure ⟨idx, st⟩ : AdversaryComp Op O₁ (CombinedState rf))).bind
      (fun sr => (OracleReduction.lowerState ((rf.combine hw).red.liftAdversary D) sr).bind
        fun p => Comp.pure (if (rf.select p.2.1).flip then !p.1 else p.1))) = _
  congr 1; funext idx
  simp only [OrientedReduction.applyToAdversary, OracleReduction.applyToAdversary,
    OracleReduction.applyToAdversaryWithState, Comp.map, Comp.bind_assoc, Comp.pure_bind]
  congr 1; funext st
  rw [hinner D idx st]
  exact Comp.bind_assoc (OracleReduction.lowerState ((rf.select idx).red.liftAdversary D) st)
    (fun a => Comp.pure (a.1, (⟨idx, a.2⟩ : CombinedState rf)))
    (fun p => Comp.pure (if (rf.select p.2.1).flip then !p.1 else p.1))

/-- Semantic consequence of `combine_applyToAdversary_eq`: running `rf.combine hw` on `D`
equals averaging `run ((rf.select idx).applyToAdversary D) o` uniformly over `idx : Fin rf.weight`. -/
theorem combine_run_eq {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (rf : ReductionFamily Op O₁ O₂) (hw : 0 < rf.weight)
    (D : AdversaryComp Op O₂ Bool) (o : OracleImpl O₁) :
    AdversaryComp.run evalOp ((rf.combine hw).applyToAdversary D) o =
      (Dist.uniformFin rf.weight hw).bind fun idx =>
        AdversaryComp.run evalOp ((rf.select idx).applyToAdversary D) o := by
  rw [combine_applyToAdversary_eq]
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    OracleReduction.evalAdversaryState, RandSpec.toDist, Dist.map_bind]
  exact Dist.bind_comm o.initialState (Dist.uniformFin rf.weight hw)
    (fun s₀ idx => (OracleReduction.evalAdversaryState evalOp o.queries ((rf.select idx).applyToAdversary D) s₀).map Prod.fst)

end ReductionFamily

/-- Computable indexed family of `WinReduction`s targeting a winning game `(O₁, Out₁)`. -/
inductive WinReductionFamily {OpI : Type} (Op : OracleSpec OpI) :
    {I₁ I₂ : Type} → OracleSpec I₁ → OracleSpec I₂ → Type → Type → Type 1 where
  /-- Empty winning-reduction family (weight `0`). -/
  | empty {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type} :
      WinReductionFamily Op O₁ O₂ Out₁ Out₂
  /-- Singleton family wrapping one `WinReduction` (weight `1`). -/
  | single {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
      (r : WinReduction Op O₁ O₂ Out₁ Out₂) : WinReductionFamily Op O₁ O₂ Out₁ Out₂
  /-- Disjoint concatenation of two winning-reduction families. -/
  | append {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
      (f₁ f₂ : WinReductionFamily Op O₁ O₂ Out₁ Out₂) : WinReductionFamily Op O₁ O₂ Out₁ Out₂
  /-- Indexed family over `Fin n` (for hybrid winning-game extractions). -/
  | family {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
      (n : Nat) (f : Fin n → WinReductionFamily Op O₁ O₂ Out₁ Out₂) : WinReductionFamily Op O₁ O₂ Out₁ Out₂
  /-- Pre-compose every `WinReduction` in `inner` with an outer `OracleReduction`. -/
  | precompose {I₁ I₂ I₃ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
      {Out₁ Out₂ : Type}
      (outer : OracleReduction Op O₂ O₃) (inner : WinReductionFamily Op O₁ O₂ Out₁ Out₂) :
      WinReductionFamily Op O₁ O₃ Out₁ Out₂

namespace WinReductionFamily

/-- Total integer weight (number of elementary `WinReduction`s) in a `WinReductionFamily`. -/
def weight {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {Out₁ Out₂ : Type} : WinReductionFamily Op O₁ O₂ Out₁ Out₂ → Nat
  | .empty        => 0
  | .single _     => 1
  | .append f₁ f₂ => f₁.weight + f₂.weight
  | .family n f   => ReductionFamily.sumFinNat n (fun i => (f i).weight)
  | .precompose _ f    => f.weight

/-- Select the `idx`-th elementary `WinReduction` from a `WinReductionFamily` (100% computable). -/
def select {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {Out₁ Out₂ : Type} :
    (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) → Fin wf.weight → WinReduction Op O₁ O₂ Out₁ Out₂
  | .empty, idx => Fin.elim0 idx
  | .single r, _ => r
  | .append f₁ f₂, idx =>
    if h : idx.val < f₁.weight then
      f₁.select ⟨idx.val, h⟩
    else
      f₂.select ⟨idx.val - f₁.weight, by have := idx.isLt; simp only [weight] at this; omega⟩
  | .family n f, idx =>
    let ⟨i, j⟩ := ReductionFamily.splitFinNat n (fun i => (f i).weight) idx
    (f i).select j
  | .precompose outer f, idx => (f.select idx).composeOuter outer

/-- Sigma state for a combined winning reduction family. -/
abbrev CombinedState {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) : Type :=
  Σ idx : Fin wf.weight, (wf.select idx).red.stateType

/-- **Choice-free computable combiner** for `WinReductionFamily`: samples `idx ← uniformFin wf.weight`
once at initialization and runs `(wf.select idx)` through finalization. Zero `Classical.choice`. -/
def combine {OpI I₁ I₂ : Type} {Op : OracleSpec OpI} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    {Out₁ Out₂ : Type}
    (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (hw : 0 < wf.weight) :
    WinReduction Op O₁ O₂ Out₁ Out₂ where
  red := {
    stateType := CombinedState wf
    initialState :=
      Comp.call (AdversaryEffect.rand (RandOp.uniformFin wf.weight hw)) fun idx =>
        ((wf.select idx).red.initialState).bind fun st =>
          Comp.pure ⟨idx, st⟩
    queries q :=
      Comp.call ReductionEffect.getState fun p =>
        OracleReduction.mapState
          (fun s => (⟨p.1, s⟩ : CombinedState wf))
          (fun p' => if h : p'.1 = p.1 then h ▸ p'.2 else p.2)
          ((wf.select p.1).red.queries q)
  }
  finalize out₂ st := (wf.select st.1).finalize out₂ st.2

/-- Syntactic characterization of `WinReductionFamily.combine`. -/
theorem combine_applyToAdversary_eq {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (hw : 0 < wf.weight) (A : AdversaryComp Op O₂ Out₂) :
    (wf.combine hw).applyToAdversary A =
      Comp.call (AdversaryEffect.rand (RandOp.uniformFin wf.weight hw)) (fun idx => (wf.select idx).applyToAdversary A) := by
  have hinner : ∀ (c : AdversaryComp Op O₂ Out₂) (idx : Fin wf.weight) (st : (wf.select idx).red.stateType),
      OracleReduction.lowerState ((wf.combine hw).red.liftAdversary c) ⟨idx, st⟩ =
      (OracleReduction.lowerState ((wf.select idx).red.liftAdversary c) st).map
        (fun p => (p.1, (⟨idx, p.2⟩ : CombinedState wf))) := by
    intro c
    induction c with
    | pure a => intro _ _; rfl
    | call q k ih =>
      intro idx st
      cases q with
      | oracle q₂ =>
        simp only [OracleReduction.liftAdversary, combine, Comp.call_bind,
          OracleReduction.lowerState, OracleReduction.lowerState_bind]
        rw [OracleReduction.lowerState_mapState
          (fun s => (⟨idx, s⟩ : CombinedState wf))
          (fun p' => if h : p'.1 = idx then h ▸ p'.2 else st)
          (fun s => by simp)
          ((wf.select idx).red.queries q₂) st]
        simp only [Comp.map, Comp.bind_assoc, Comp.pure_bind]
        congr 1; funext p
        exact ih p.1 idx p.2
      | rand rd =>
        simp only [OracleReduction.liftAdversary, OracleReduction.lowerState, Comp.map_call]
        congr 1; funext x; exact ih x idx st
      | op p =>
        simp only [OracleReduction.liftAdversary, OracleReduction.lowerState, Comp.map_call]
        congr 1; funext y; exact ih y idx st
  unfold WinReduction.applyToAdversary OracleReduction.applyToAdversaryWithState
  rw [Comp.bind_assoc]
  change Comp.call (AdversaryEffect.rand (RandOp.uniformFin wf.weight hw)) (fun idx : Fin wf.weight =>
      (((wf.select idx).red.initialState).bind fun st => (Comp.pure ⟨idx, st⟩ : AdversaryComp Op O₁ (CombinedState wf))).bind
      (fun sr => (OracleReduction.lowerState ((wf.combine hw).red.liftAdversary A) sr).bind
        fun p => (wf.select p.2.1).finalize p.1 p.2.2)) = _
  congr 1; funext idx
  simp only [Comp.bind_assoc, Comp.pure_bind]
  congr 1; funext st
  rw [hinner A idx st]
  exact Comp.bind_assoc (OracleReduction.lowerState ((wf.select idx).red.liftAdversary A) st)
    (fun a => Comp.pure (a.1, (⟨idx, a.2⟩ : CombinedState wf)))
    (fun p => (wf.select p.2.1).finalize p.1 p.2.2)

/-- Semantic consequence of `WinReductionFamily.combine`: joint `(out, finalState)` distribution
equals uniform average over `idx : Fin wf.weight`. -/
theorem combine_runWithState_eq {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (hw : 0 < wf.weight)
    (A : AdversaryComp Op O₂ Out₂) (o : OracleImpl O₁) :
    AdversaryComp.runWithState evalOp ((wf.combine hw).applyToAdversary A) o =
      (Dist.uniformFin wf.weight hw).bind fun idx =>
        AdversaryComp.runWithState evalOp ((wf.select idx).applyToAdversary A) o := by
  rw [combine_applyToAdversary_eq]
  simp only [AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    OracleReduction.evalAdversaryState, RandSpec.toDist]
  exact Dist.bind_comm o.initialState (Dist.uniformFin wf.weight hw)
    (fun s₀ idx => OracleReduction.evalAdversaryState evalOp o.queries ((wf.select idx).applyToAdversary A) s₀)

end WinReductionFamily

end ConstructiveReductions
