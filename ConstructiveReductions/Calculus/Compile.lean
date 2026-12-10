import ConstructiveReductions.Calculus.ProofTree

/-!
# Computable Reduction Compiler (`ReductionBundle`, `compileInd`, `compileWin`)

Compiles any `IndProof` or `WinProof` into a 100% computable `ReductionBundle` containing:
- An explicit `ReductionFamily` (hence a single choice-free computable attack program `R_j`) for
  each indistinguishability assumption `j`,
- An explicit `WinReductionFamily` (hence a single choice-free computable extractor `E_ℓ`) for
  each winning-game assumption `ℓ`,
- The exact rational statistical loss `statLoss : Rat`.
-/

namespace ConstructiveReductions

/-- Explicit, 100% computable collection of reductions extracted from an indistinguishability
game-hopping proof. Contains zero `Prop` fields so that standalone definitions of type
`IndReductionBundle` depend on **zero axioms** (verified by `#audit_constructive`). -/
structure IndReductionBundle {OpI IIdx WIdx I : Type} (Op : OracleSpec OpI)
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx)
    (O : OracleSpec I) : Type 1 where
  /-- Reduction family compiled for each indistinguishability assumption `j : IIdx`. -/
  indReds  : (j : IIdx) → ReductionFamily Op (IndAs.assumptions j).O O
  /-- Winning-reduction family compiled for each winning-game assumption `ℓ : WIdx`. -/
  winReds  : (ℓ : WIdx) → WinReductionFamily Op (WinAs.assumptions ℓ).O O (WinAs.assumptions ℓ).Out Bool
  /-- Accumulated exact rational statistical distance loss across all `obsClose` hops. -/
  statLoss : Rat

namespace IndReductionBundle

/-- Total weight across all indistinguishability and winning-game assumptions. -/
def totalWeight {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (B : IndReductionBundle Op IndAs WinAs O) : Nat :=
  (IndAs.indices.map fun j => (B.indReds j).weight).sum +
  (WinAs.indices.map fun ℓ => (B.winReds ℓ).weight).sum

/-- Empty reduction bundle with statistical loss `δ`. -/
def pureLoss {OpI IIdx WIdx I : Type} (Op : OracleSpec OpI)
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx)
    (O : OracleSpec I) (δ : Rat) : IndReductionBundle Op IndAs WinAs O where
  indReds _ := .empty
  winReds _ := .empty
  statLoss  := δ

/-- Combine two bundles across a `trans` hop. -/
def append {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (B₁ B₂ : IndReductionBundle Op IndAs WinAs O) : IndReductionBundle Op IndAs WinAs O where
  indReds j := .append (B₁.indReds j) (B₂.indReds j)
  winReds ℓ := .append (B₁.winReds ℓ) (B₂.winReds ℓ)
  statLoss  := B₁.statLoss + B₂.statLoss

/-- Flip all indistinguishability reductions across a `symm` hop. -/
def flip {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (B : IndReductionBundle Op IndAs WinAs O) : IndReductionBundle Op IndAs WinAs O where
  indReds j := .flip (B.indReds j)
  winReds ℓ := B.winReds ℓ
  statLoss  := B.statLoss

/-- Compose an outer `OracleReduction` onto every reduction in a bundle. -/
def precompose {OpI IIdx WIdx I₁ I₂ : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : OracleReduction Op O₁ O₂) (B : IndReductionBundle Op IndAs WinAs O₁) :
    IndReductionBundle Op IndAs WinAs O₂ where
  indReds j := .precompose r (B.indReds j)
  winReds ℓ := .precompose r (B.winReds ℓ)
  statLoss  := B.statLoss

/-- Combine an `n`-step hybrid family of bundles across a `longSequence` hop. -/
def family {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (n : Nat) (Bs : Fin n → IndReductionBundle Op IndAs WinAs O) :
    IndReductionBundle Op IndAs WinAs O where
  indReds j := .family n (fun i => (Bs i).indReds j)
  winReds ℓ := .family n (fun i => (Bs i).winReds ℓ)
  statLoss  := sumRat ((List.finRange n).map fun i => (Bs i).statLoss)

/-- Extract the explicit computable attack program targeting indistinguishability assumption `j`
(whenever `0 < (B.indReds j).weight`). -/
def indAttack {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (B : IndReductionBundle Op IndAs WinAs O) (j : IIdx)
    (hw : 0 < (B.indReds j).weight) :
    WinReduction Op (IndAs.assumptions j).O O Bool Bool :=
  (B.indReds j).combine hw

/-- Extract the explicit computable attack program targeting winning-game assumption `ℓ`
(whenever `0 < (B.winReds ℓ).weight`). -/
def winAttack {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (B : IndReductionBundle Op IndAs WinAs O) (ℓ : WIdx)
    (hw : 0 < (B.winReds ℓ).weight) :
    WinReduction Op (WinAs.assumptions ℓ).O O (WinAs.assumptions ℓ).Out Bool :=
  (B.winReds ℓ).combine hw

end IndReductionBundle

/-- **Computable Compiler (`compileInd`)**: extracts an explicit `IndReductionBundle` from
any `IndProof` tree without using `Classical.choice`. -/
def compileInd {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} :
    IndProof evalOp IndAs WinAs q_b o₁ o₂ → IndReductionBundle Op IndAs WinAs O
  | .assumption j _ =>
      letI := IndAs.decEq
      { indReds := fun k =>
          if h : k = j then
            match h with
            | rfl => ReductionFamily.single (OrientedReduction.identity Op _)
          else .empty
        winReds := fun _ => .empty
        statLoss := 0 }
  | .obsClose _ δ _ _ =>
      IndReductionBundle.pureLoss Op IndAs WinAs O δ
  | .untilBad ℓ _ r_ext _ =>
      letI := WinAs.decEq
      { indReds := fun _ => .empty
        winReds := fun k =>
          if h : k = ℓ then
            match h with
            | rfl => WinReductionFamily.single r_ext
          else .empty
        statLoss := 0 }
  | .reduction r _ _ _ π =>
      IndReductionBundle.precompose r (compileInd π)
  | .symm _ π =>
      IndReductionBundle.flip (compileInd π)
  | .trans _ _ π₁ π₂ =>
      IndReductionBundle.append (compileInd π₁) (compileInd π₂)
  | .longSequence n _ _ step =>
      IndReductionBundle.family n (fun i => compileInd (step i))

/-- Nonnegativity of `statLoss` extracted by `compileInd`. -/
theorem compileInd_statLoss_nonneg {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂) :
    0 ≤ (compileInd π).statLoss := by
  induction π with
  | assumption => simp [compileInd]
  | obsClose _ δ hδ _ => exact hδ
  | untilBad => simp [compileInd]
  | reduction _ _ _ _ _ ih => exact ih
  | symm _ _ ih => exact ih
  | trans _ _ _ _ ih₁ ih₂ =>
    simp only [compileInd, IndReductionBundle.append]
    grind
  | longSequence n _ _ _ ih =>
    simp only [compileInd, IndReductionBundle.family]
    apply sumRat_nonneg
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
    exact ih i

/-- Explicit, 100% computable reduction bundle for a **winning-game** proof `WinProof`.
Every assumption attack is a `WinReduction` converting an `Out`-outputting protocol adversary
into either a Boolean distinguisher for `IndAs j` or a winning-game solver for `WinAs ℓ`. -/
structure WinReductionBundle {OpI IIdx WIdx I : Type} (Op : OracleSpec OpI)
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx)
    (O : OracleSpec I) (Out : Type) : Type 1 where
  /-- Distinguisher reduction family compiled for each indistinguishability assumption `j : IIdx`. -/
  indReds  : (j : IIdx) → WinReductionFamily Op (IndAs.assumptions j).O O Bool Out
  /-- Winning-reduction family compiled for each winning-game assumption `ℓ : WIdx`. -/
  winReds  : (ℓ : WIdx) → WinReductionFamily Op (WinAs.assumptions ℓ).O O (WinAs.assumptions ℓ).Out Out
  /-- Accumulated exact rational statistical / ideal loss. -/
  statLoss : Rat

/-- Compose a `WinReduction` with an inner `WinReduction`: runs `outer` on `A` to produce
an `AdversaryComp Op O₂ Out₂`, then runs `inner` on that! (Exact sequential black-box composition
at the adversary level.) -/
def WinReduction.composeWin {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ Out₃ : Type}
    (inner : WinReduction Op O₁ O₂ Out₁ Out₂) (outer : WinReduction Op O₂ O₃ Out₂ Out₃) :
    WinReduction Op O₁ O₃ Out₁ Out₃ where
  red := inner.red.compose outer.red
  finalize out₃ st :=
    (OracleReduction.lowerState (inner.red.liftAdversary (outer.finalize out₃ st.1)) st.2).bind
      fun p => inner.finalize p.1 p.2

/-- Syntactic composition law for `WinReduction.composeWin`. -/
theorem WinReduction.applyToAdversary_composeWin {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ Out₃ : Type}
    (inner : WinReduction Op O₁ O₂ Out₁ Out₂) (outer : WinReduction Op O₂ O₃ Out₂ Out₃)
    (A : AdversaryComp Op O₃ Out₃) :
    (inner.composeWin outer).applyToAdversary A = inner.applyToAdversary (outer.applyToAdversary A) := by
  unfold applyToAdversary composeWin OracleReduction.applyToAdversaryWithState
  simp only [Comp.bind_assoc, OracleReduction.liftAdversary_bind, OracleReduction.lowerState_bind]
  change (inner.red.initialState.bind fun s₁ => OracleReduction.lowerState (inner.red.liftAdversary outer.red.initialState) s₁).bind
      (fun p => (OracleReduction.lowerState ((inner.red.compose outer.red).liftAdversary A) p).bind fun q =>
        (OracleReduction.lowerState (inner.red.liftAdversary (outer.finalize q.1 q.2.1)) q.2.2).bind fun r =>
          inner.finalize r.1 r.2) = _
  rw [Comp.bind_assoc]
  congr 1; funext s₁
  apply congrArg (Comp.bind (OracleReduction.lowerState (inner.red.liftAdversary outer.red.initialState) s₁))
  funext ⟨s₂, s₁'⟩
  rw [OracleReduction.lowerState_compose_liftAdversary inner.red outer.red A s₂ s₁']
  exact Comp.bind_assoc
    (OracleReduction.lowerState (inner.red.liftAdversary (OracleReduction.lowerState (outer.red.liftAdversary A) s₂)) s₁')
    (fun a => Comp.pure (a.1.1, (a.1.2, a.2)))
    (fun q => (OracleReduction.lowerState (inner.red.liftAdversary (outer.finalize q.1 q.2.1)) q.2.2).bind
      fun r => inner.finalize r.1 r.2)

/-- Lift a `ReductionFamily` through an outer `WinReduction` producing a `Bool` distinguisher. -/
def ReductionFamily.composeWin {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (outer : WinReduction Op O₂ O₃ Bool Out) (rf : ReductionFamily Op O₁ O₂) :
    WinReductionFamily Op O₁ O₃ Bool Out :=
  .family rf.weight (fun idx => .single ((WinReduction.ofOriented (rf.select idx)).composeWin outer))

/-- Lift a `WinReductionFamily` through an outer `WinReduction`. -/
def WinReductionFamily.composeWin {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ Out₃ : Type}
    (outer : WinReduction Op O₂ O₃ Out₂ Out₃) (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) :
    WinReductionFamily Op O₁ O₃ Out₁ Out₃ :=
  .family wf.weight (fun idx => .single ((wf.select idx).composeWin outer))

/-- **Computable Compiler (`compileWin`)**: extracts an explicit `WinReductionBundle` from
any `WinProof` tree. -/
def compileWin {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {Out : Type} {W : WinGame O Out} :
    WinProof evalOp IndAs WinAs q_b W → WinReductionBundle Op IndAs WinAs O Out
  | .ideal _ _ δ _ _ =>
      { indReds := fun _ => .empty
        winReds := fun _ => .empty
        statLoss := δ }
  | .winAssumption ℓ _ =>
      letI := WinAs.decEq
      { indReds := fun _ => .empty
        winReds := fun k =>
          if h : k = ℓ then
            match h with
            | rfl => WinReductionFamily.single {
              red := OracleReduction.identity Op _
              finalize := fun out _ => Comp.pure out
            }
          else .empty
        statLoss := 0 }
  | .winReduction r _ _ _ _ _ _ π =>
      let B := compileWin π
      { indReds := fun j => (B.indReds j).composeWin r
        winReds := fun ℓ => (B.winReds ℓ).composeWin r
        statLoss := B.statLoss }
  | .hopInd _ _ _ _ _ _ toDist _ _ πInd πWin =>
      let BInd := compileInd πInd
      let BWin := compileWin πWin
      { indReds := fun j => .append ((BInd.indReds j).composeWin toDist) (BWin.indReds j)
        winReds := fun ℓ => .append ((BInd.winReds ℓ).composeWin toDist) (BWin.winReds ℓ)
        statLoss := BInd.statLoss + BWin.statLoss }

end ConstructiveReductions
