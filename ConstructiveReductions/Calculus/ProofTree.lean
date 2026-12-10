import ConstructiveReductions.Calculus.Assumptions

/-!
# Game-Hopping Proof Trees (`IndProof` and `WinProof`)

Proof-relevant (`Type 1`) syntactic game-hopping proof trees supporting:
- Indistinguishability assumptions (`assumption`)
- Exact observational equivalence & statistical closeness (`obsClose`)
- Constructive Identical-Until-Bad extraction to search assumptions (`untilBad`)
- Query-aware reductions (`reduction` with explicit `QueryBound`)
- Symmetry (`symm`), transitivity (`trans`), and parameterized hybrid sequences (`longSequence`)
- Winning-game proofs (`WinProof`) bridging search games and indistinguishability hops
-/

namespace ConstructiveReductions

/-- Proof-relevant game-hopping derivation showing that `o₁` and `o₂` are indistinguishable
up to `q_b` queries under indistinguishability assumptions `IndAs` and winning-game
assumptions `WinAs`. -/
inductive IndProof {OpI IIdx WIdx : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op)
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx) :
    (q_b : ENat) → {I : Type} → {O : OracleSpec I} → OracleImpl O → OracleImpl O → Type 1 where
  /-- Direct appeal to indistinguishability assumption `j : IIdx`. -/
  | assumption (j : IIdx) (q_b : ENat) :
      IndProof evalOp IndAs WinAs q_b (IndAs.left j) (IndAs.right j)
  /-- Quantitative observational closeness hop with statistical distance `δ ≥ 0`. -/
  | obsClose {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
      (q_b : ENat) (δ : Rat) (hδ : 0 ≤ δ) (h : ObsClose o₁ o₂ q_b δ) :
      IndProof evalOp IndAs WinAs q_b o₁ o₂
  /-- Constructive Identical-Until-Bad hop backed by extractor `r_ext` for winning assumption `ℓ`. -/
  | untilBad {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
      (ℓ : WIdx) (q_b : ENat)
      (r_ext : WinReduction Op (WinAs.assumptions ℓ).O O (WinAs.assumptions ℓ).Out Bool)
      (h : UntilBadSpec evalOp o₁ o₂ q_b (WinAs.game ℓ) r_ext) :
      IndProof evalOp IndAs WinAs q_b o₁ o₂
  /-- Wrap an inner proof through a stateful `OracleReduction` `r` with query bound `hq`. -/
  | reduction {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
      (r : OracleReduction Op O₁ O₂) {o₁ o₂ : OracleImpl O₁}
      (q_out q_in : ENat) (hq : r.QueryBound q_out q_in) :
      IndProof evalOp IndAs WinAs q_in o₁ o₂ →
      IndProof evalOp IndAs WinAs q_out (r.apply evalOp o₁) (r.apply evalOp o₂)
  /-- Symmetry: reverses `o₁ ≈ o₂` into `o₂ ≈ o₁` (compiles by flipping orientation bits). -/
  | symm {I : Type} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} (q_b : ENat) :
      IndProof evalOp IndAs WinAs q_b o₁ o₂ →
      IndProof evalOp IndAs WinAs q_b o₂ o₁
  /-- Transitivity: chains `o₁ ≈ om` and `om ≈ o₂` (compiles by appending reduction families). -/
  | trans {I : Type} {O : OracleSpec I} {o₁ : OracleImpl O} (om : OracleImpl O) {o₂ : OracleImpl O}
      (q_b : ENat) :
      IndProof evalOp IndAs WinAs q_b o₁ om →
      IndProof evalOp IndAs WinAs q_b om o₂ →
      IndProof evalOp IndAs WinAs q_b o₁ o₂
  /-- Indexed hybrid sequence of length `n` connecting `ro 0` to `ro (Fin.last n)`. -/
  | longSequence {I : Type} {O : OracleSpec I} (n : Nat) (q_b : ENat)
      (ro : Fin (n + 1) → OracleImpl O) :
      ((i : Fin n) → IndProof evalOp IndAs WinAs q_b (ro i.castSucc) (ro i.succ)) →
      IndProof evalOp IndAs WinAs q_b (ro 0) (ro (Fin.last n))

namespace IndProof

/-- Promote an exact `ObsEq` proof to `IndProof` for any query bound `q_b`. -/
def ofObsEq {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (h : ObsEq o₁ o₂) : IndProof evalOp IndAs WinAs q_b o₁ o₂ :=
  .obsClose q_b 0 (by grind) (ObsClose.of_obsEq h q_b)

/-- Promote a query-bounded `ObsEqBounded` proof to `IndProof`. -/
def ofObsEqBounded {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (h : ObsEqBounded o₁ o₂ q_b) : IndProof evalOp IndAs WinAs q_b o₁ o₂ :=
  .obsClose q_b 0 (by grind) h

/-- Reflexive `IndProof` (zero assumptions, zero loss). -/
def refl {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} (o : OracleImpl O) :
    IndProof evalOp IndAs WinAs q_b o o :=
  .obsClose q_b 0 (by grind) (ObsClose.refl o q_b)

/-- Weaken query bound `q₂` to `q₁ ≤ q₂` in an `IndProof` (computable!). -/
def mono {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q₁ q₂ : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (hle : q₁ ≤ q₂) :
    IndProof evalOp IndAs WinAs q₂ o₁ o₂ →
    IndProof evalOp IndAs WinAs q₁ o₁ o₂
  | .assumption j _ => .assumption j q₁
  | .obsClose _ δ hδ h => .obsClose q₁ δ hδ (ObsClose.mono_queries h hle)
  | .untilBad ℓ _ r_ext h =>
      .untilBad ℓ q₁ r_ext (fun D hD => h D (Comp.QueryLe.mono hD hle))
  | .reduction r _ q_in hq π =>
      .reduction r q₁ q_in (fun A hA => hq A (Comp.QueryLe.mono hA hle)) π
  | .symm _ π => .symm q₁ (mono hle π)
  | .trans om _ π₁ π₂ => .trans om q₁ (mono hle π₁) (mono hle π₂)
  | .longSequence n _ ro step => .longSequence n q₁ ro (fun i => mono hle (step i))

/-- Lift an `IndProof` with empty assumptions into any assumption suites. -/
def liftEmpty {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} :
    IndProof evalOp IndAssumptions.empty WinAssumptions.empty q_b o₁ o₂ →
    IndProof evalOp IndAs WinAs q_b o₁ o₂
  | .assumption j _ => Empty.elim j
  | .obsClose q δ hδ h => .obsClose q δ hδ h
  | .untilBad ℓ _ _ _ => Empty.elim ℓ
  | .reduction r q_out q_in hq π => .reduction r q_out q_in hq (liftEmpty π)
  | .symm q π => .symm q (liftEmpty π)
  | .trans om q π₁ π₂ => .trans om q (liftEmpty π₁) (liftEmpty π₂)
  | .longSequence n q ro step => .longSequence n q ro (fun i => liftEmpty (step i))

/-- Convenience helper for Hopscotch-style `long_step` with explicit start/end endpoints. -/
def longStep {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I}
    (n : Nat) (ro : Fin (n + 1) → OracleImpl O)
    (o_start o_end : OracleImpl O)
    (hStart : IndProof evalOp IndAs WinAs q_b o_start (ro 0))
    (hEnd : IndProof evalOp IndAs WinAs q_b (ro (Fin.last n)) o_end)
    (hStep : (i : Fin n) → IndProof evalOp IndAs WinAs q_b (ro i.castSucc) (ro i.succ)) :
    IndProof evalOp IndAs WinAs q_b o_start o_end :=
  .trans (ro 0) q_b hStart (.trans (ro (Fin.last n)) q_b (.longSequence n q_b ro hStep) hEnd)

/-- Map assumption indices along embeddings `fI : I₁ → I₂` and `fW : W₁ → W₂` that preserve games. -/
def liftLeft {OpI I₁ I₂ W₁ W₂ I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndA : IndAssumptions I₁} {IndB : IndAssumptions I₂}
    {WinA : WinAssumptions W₁} {WinB : WinAssumptions W₂}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} :
    IndProof evalOp IndA WinA q_b o₁ o₂ →
    IndProof evalOp (IndA ⊕ᵢ IndB) (WinA ⊕ᵥ WinB) q_b o₁ o₂
  | .assumption j q => .assumption (Sum.inl j : I₁ ⊕ I₂) q
  | .obsClose q δ hδ h => .obsClose q δ hδ h
  | .untilBad ℓ q r_ext h => .untilBad (Sum.inl ℓ : W₁ ⊕ W₂) q r_ext h
  | .reduction r q_out q_in hq π => .reduction r q_out q_in hq (liftLeft π)
  | .symm q π => .symm q (liftLeft π)
  | .trans om q π₁ π₂ => .trans om q (liftLeft π₁) (liftLeft π₂)
  | .longSequence n q ro step => .longSequence n q ro (fun i => liftLeft (step i))

def liftRight {OpI I₁ I₂ W₁ W₂ I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndA : IndAssumptions I₁} {IndB : IndAssumptions I₂}
    {WinA : WinAssumptions W₁} {WinB : WinAssumptions W₂}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} :
    IndProof evalOp IndB WinB q_b o₁ o₂ →
    IndProof evalOp (IndA ⊕ᵢ IndB) (WinA ⊕ᵥ WinB) q_b o₁ o₂
  | .assumption j q => .assumption (Sum.inr j : I₁ ⊕ I₂) q
  | .obsClose q δ hδ h => .obsClose q δ hδ h
  | .untilBad ℓ q r_ext h => .untilBad (Sum.inr ℓ : W₁ ⊕ W₂) q r_ext h
  | .reduction r q_out q_in hq π => .reduction r q_out q_in hq (liftRight π)
  | .symm q π => .symm q (liftRight π)
  | .trans om q π₁ π₂ => .trans om q (liftRight π₁) (liftRight π₂)
  | .longSequence n q ro step => .longSequence n q ro (fun i => liftRight (step i))

/-- **Compositional assumption substitution (`subst`)**:
Given a proof `π₁` of `o₁ ≈ o₂` over assumptions `(IndA ⊕ IndB, WinA)` and proofs `π₂ b`
discharging every assumption `b ∈ IndB` using `(IndC, WinC)` (valid for unbounded inner queries),
produces a single composed proof over `(IndA ⊕ IndC, WinA ⊕ WinC)`. -/
def subst {OpI IA IB IC WA WC I : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}
    {IndA : IndAssumptions IA} {IndB : IndAssumptions IB} {IndC : IndAssumptions IC}
    {WinA : WinAssumptions WA} {WinC : WinAssumptions WC}
    (π₂ : (b : IB) → IndProof evalOp IndC WinC .top (IndB.left b) (IndB.right b))
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O} :
    IndProof evalOp (IndA ⊕ᵢ IndB) WinA q_b o₁ o₂ →
    IndProof evalOp (IndA ⊕ᵢ IndC) (WinA ⊕ᵥ WinC) q_b o₁ o₂
  | .assumption (.inl a) q => .assumption (Sum.inl a : IA ⊕ IC) q
  | .assumption (.inr b) q => liftRight (mono (ENat.le_top q) (π₂ b))
  | .obsClose q δ hδ h => .obsClose q δ hδ h
  | .untilBad ℓ q r_ext h => .untilBad (Sum.inl ℓ : WA ⊕ WC) q r_ext h
  | .reduction r q_out q_in hq π => .reduction r q_out q_in hq (subst π₂ π)
  | .symm q π => .symm q (subst π₂ π)
  | .trans om q π₁ π₂' => .trans om q (subst π₂ π₁) (subst π₂ π₂')
  | .longSequence n q ro step => .longSequence n q ro (fun i => subst π₂ (step i))

end IndProof

/-- Proof-relevant reduction tree for a **search/winning game** `W : WinGame O Out`:
supports direct reduction to a `WinGame` assumption, statistical/ideal winning bounds,
and hopping between winning games via an `IndProof` whose distinguisher checks `W.win`! -/
inductive WinProof {OpI IIdx WIdx : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op)
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx) :
    (q_b : ENat) → {I : Type} → {O : OracleSpec I} → {Out : Type} → WinGame O Out → Type 1 where
  /-- Ideal / information-theoretic winning bound `winProbability A W ≤ δ`. -/
  | ideal {I : Type} {O : OracleSpec I} {Out : Type} (q_b : ENat) (W : WinGame O Out)
      (δ : Rat) (hδ : 0 ≤ δ)
      (h : ∀ A : AdversaryComp Op O Out, AdversaryQueryLe q_b A → winProbability evalOp A W ≤ δ) :
      WinProof evalOp IndAs WinAs q_b W
  /-- Direct appeal to winning-game assumption `ℓ : WIdx`. -/
  | winAssumption (ℓ : WIdx) (q_b : ENat) :
      WinProof evalOp IndAs WinAs q_b (WinAs.game ℓ)
  /-- Reduce winning game `W₂` to `W₁` via an explicit computable `WinReduction` `r`. -/
  | winReduction {I₁ I₂ : Type} {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
      (r : WinReduction Op O₁ O₂ Out₁ Out₂) (q_out q_in : ENat)
      (W₁ : WinGame O₁ Out₁) (W₂ : WinGame O₂ Out₂)
      (hq : ∀ A : AdversaryComp Op O₂ Out₂, AdversaryQueryLe q_out A → AdversaryQueryLe q_in (r.applyToAdversary A))
      (hwin : ∀ A : AdversaryComp Op O₂ Out₂, AdversaryQueryLe q_out A →
        winProbability evalOp A W₂ ≤ winProbability evalOp (r.applyToAdversary A) W₁) :
      WinProof evalOp IndAs WinAs q_in W₁ →
      WinProof evalOp IndAs WinAs q_out W₂
  /-- Hop from winning game `W₁` to `W₂` via an indistinguishability proof `o₁ ≈ o₂` and distinguisher wrapper `toDist`. -/
  | hopInd {I I' : Type} {O : OracleSpec I} {O' : OracleSpec I'} {Out : Type}
      (q_b q_ind : ENat) (W₁ W₂ : WinGame O Out)
      (o₁ o₂ : OracleImpl O')
      (toDist : WinReduction Op O' O Bool Out)
      (hq : ∀ A : AdversaryComp Op O Out, AdversaryQueryLe q_b A → AdversaryQueryLe q_ind (toDist.applyToAdversary A))
      (hbridge : ∀ A : AdversaryComp Op O Out, AdversaryQueryLe q_b A →
        winProbability evalOp A W₁ - winProbability evalOp A W₂ ≤ unsignedAdvantage evalOp (toDist.applyToAdversary A) o₁ o₂) :
      IndProof evalOp IndAs WinAs q_ind o₁ o₂ →
      WinProof evalOp IndAs WinAs q_b W₂ →
      WinProof evalOp IndAs WinAs q_b W₁

end ConstructiveReductions
