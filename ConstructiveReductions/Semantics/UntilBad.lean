import ConstructiveReductions.Semantics.ObsClose

/-!
# Constructive Identical-Until-Bad (`UntilBadSpec` & Fundamental Lemma of Game Playing)

Formalizes the Fundamental Lemma of Game Playing **constructively**:
when two oracles `o₁` and `o₂` behave identically until a bad event triggers, and an
explicit computable extractor `r_ext : WinReduction Op O₁ O₂ Out₁ Bool` wins a target
`WinGame W` whenever that bad event occurs, we obtain:
`|signedAdvantage D o₁ o₂| ≤ winProbability (r_ext.applyToAdversary D) W`.

This enables constructive reductions from indistinguishability hops directly to search
assumptions such as fixed-function collision resistance (Bernstein–Lange B.7's `E_k ∘ H`)
and native EUF-CMA unforgeability.
-/

namespace ConstructiveReductions

/-- Constructive Identical-Until-Bad specification: any `q_b`-query distinguisher `D`
between `o₁` and `o₂` has distinguishing advantage bounded by the winning probability
of `r_ext.applyToAdversary D` in winning game `W`. -/
def UntilBadSpec {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ : Type}
    (evalOp : OpEval Op) (o₁ o₂ : OracleImpl O₂) (q_b : ENat)
    (W : WinGame O₁ Out₁) (r_ext : WinReduction Op O₁ O₂ Out₁ Bool) : Prop :=
  ∀ (D : AdversaryComp Op O₂ Bool), AdversaryQueryLe q_b D →
    unsignedAdvantage evalOp D o₁ o₂ ≤ winProbability evalOp (r_ext.applyToAdversary D) W

/-- A bad-flagged joint oracle coupling witnessing `UntilBadSpec`:
- Maintains a joint state `S` with a monotone flag `bad : S → Bool` (once `true`, stays `true`).
- Left projection simulates `o₁`; right projection simulates `o₂`.
- Whenever `bad s = false` on entry AND `bad s' = false` on exit of a step, the two outputs agree
  (and in fact the step agrees on the non-bad branch: `o₁` and `o₂` agree as long as `bad` never triggers!).
- Meanwhile, the left simulation is coupled with `r_ext` so that `Pr[bad at end] ≤ winProbability (r_ext(D)) W`. -/
structure BadEventCoupling {I : Type} {O : OracleSpec I}
    (o₁ o₂ : OracleImpl O) where
  /-- Joint coupled state type for both oracles. -/
  jointState : Type
  /-- Monotone bad-event flag on joint states. -/
  bad        : jointState → Bool
  /-- Projection from joint state to `o₁.stateType`. -/
  proj₁      : jointState → o₁.stateType
  /-- Projection from joint state to `o₂.stateType`. -/
  proj₂      : jointState → o₂.stateType
  /-- Joint initial state distribution. -/
  init       : Dist jointState
  /-- Left projection of `init` equals `o₁.initialState`. -/
  init_proj₁ : init.map proj₁ = o₁.initialState
  /-- Right projection of `init` equals `o₂.initialState`. -/
  init_proj₂ : init.map proj₂ = o₂.initialState
  /-- Every state in the support of `init` starts with `bad = false`. -/
  init_clean : ∀ s, Dist.inSupport s init → bad s = false
  /-- Joint transition producing `(out₁, out₂, nextJointState)`. -/
  step       : (q : I) → jointState → Dist (O q × O q × jointState)
  /-- Left marginal of `step` equals `o₁.queries q (proj₁ s)`. -/
  step_proj₁ : ∀ q s, (step q s).map (fun t => (t.1, proj₁ t.2.2)) = o₁.queries q (proj₁ s)
  /-- Right marginal of `step` equals `o₂.queries q (proj₂ s)`. -/
  step_proj₂ : ∀ q s, (step q s).map (fun t => (t.2.1, proj₂ t.2.2)) = o₂.queries q (proj₂ s)
  /-- Monotonicity: once `bad` is `true`, it remains `true`. -/
  bad_mono   : ∀ q s t, bad s = true → Dist.inSupport t (step q s) → bad t.2.2 = true
  /-- Identical-until-bad: from a clean state, if the step stays clean, outputs are identical! -/
  identical_until_bad : ∀ q s t,
    bad s = false → Dist.inSupport t (step q s) → bad t.2.2 = false → t.1 = t.2.1

/-- Run an adversary `D` against a `BadEventCoupling`, returning the probability that
`bad` ever becomes `true` during the left execution (`proj₁`). -/
def BadEventCoupling.runJointLeft {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (B : BadEventCoupling o₁ o₂)
    {Out : Type} : AdversaryComp Op O Out → B.jointState → Dist (Out × B.jointState)
  | .pure a, s            => Dist.pure (a, s)
  | .call (.oracle q) k, s => (B.step q s).bind fun t => B.runJointLeft evalOp (k t.1) t.2.2
  | .call (.rand r) k, s  => (RandSpec.toDist r).bind fun x => B.runJointLeft evalOp (k x) s
  | .call (.op p) k, s    => B.runJointLeft evalOp (k (evalOp p)) s

/-- Probability that `bad` triggers when running `D` in `B.runJointLeft`. -/
def BadEventCoupling.probBad {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (B : BadEventCoupling o₁ o₂)
    {Out : Type} (D : AdversaryComp Op O Out) : Rat :=
  Dist.probEvent (B.init.bind fun s => B.runJointLeft evalOp D s) (fun p => B.bad p.2)

/-- Helper: once `bad s = true`, `B.runJointLeft` ends in a state with `bad = true` with probability `1`. -/
theorem BadEventCoupling.probBad_of_bad {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (B : BadEventCoupling o₁ o₂)
    {Out : Type} (D : AdversaryComp Op O Out) (s : B.jointState) (hb : B.bad s = true) :
    Dist.probEvent (B.runJointLeft evalOp D s) (fun p => B.bad p.2) = 1 := by
  induction D generalizing s with
  | pure a =>
    simp only [runJointLeft, Dist.probEvent, Dist.expect_pure, hb, ↓reduceIte]
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      simp only [runJointLeft, Dist.probEvent, Dist.expect_bind]
      have hcongr : (B.step q₁ s).bind (fun t => (B.runJointLeft evalOp (k t.1) t.2.2).map (fun p => B.bad p.2)) =
          (B.step q₁ s).bind (fun _ => Dist.pure true) := by
        apply Dist.bind_congr_support
        intro t ht
        have hbt := B.bad_mono q₁ s t hb ht
        have h1 := ih t.1 t.2.2 hbt
        apply Dist.ext
        intro g
        simp only [Dist.expect_map, Dist.expect_pure]
        -- Since `probEvent = 1`, `bad = true` almost surely
        have hbool : (B.runJointLeft evalOp (k t.1) t.2.2).expect (fun p => if B.bad p.2 then 1 else 0) = 1 := h1
        have h0 : (B.runJointLeft evalOp (k t.1) t.2.2).expect (fun p => if B.bad p.2 then 0 else 1) = 0 := by
          have hadd : (fun p : Out × B.jointState => (if B.bad p.2 then (1 : Rat) else 0) + (if B.bad p.2 then 0 else 1)) =
              fun _ => 1 := by funext p; cases B.bad p.2 <;> grind
          have he := congrArg (Dist.expect (B.runJointLeft evalOp (k t.1) t.2.2)) hadd
          rw [Dist.expect_add, Dist.expect_const, hbool] at he
          grind
        have hdiff : (B.runJointLeft evalOp (k t.1) t.2.2).expect (fun p => g (B.bad p.2) - g true) = 0 := by
          have hmul : (fun p : Out × B.jointState => g (B.bad p.2) - g true) =
              (fun p => (g false - g true) * (if B.bad p.2 then 0 else 1)) := by
            funext p; cases B.bad p.2 <;> grind
          rw [hmul, Dist.expect_mul_left, h0]; grind
        rw [Dist.expect_sub, Dist.expect_const] at hdiff
        grind
      have hexp := congrArg (fun d => d.expect (fun b => if b then (1 : Rat) else 0)) hcongr
      simp only [Dist.expect_bind, Dist.expect_map, Dist.expect_pure, Dist.expect_const] at hexp
      exact hexp
    | rand r =>
      simp only [runJointLeft, Dist.probEvent, Dist.expect_bind]
      have hcongr : (fun x : RandSpec r => (B.runJointLeft evalOp (k x) s).expect (fun p => if B.bad p.2 then (1 : Rat) else 0)) =
          (fun _ => 1) := by funext x; exact ih x s hb
      rw [hcongr, Dist.expect_const]
    | op p => exact ih (evalOp p) s hb

/-- **Fundamental Lemma of Game Playing (Core)**:
For every `D` and every joint state `s`,
`|Pr[D^{o₁}(proj₁ s) = 1] - Pr[D^{o₂}(proj₂ s) = 1]| ≤ Pr[bad in runJointLeft D s]`. -/
theorem BadEventCoupling.fundamental_core {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (B : BadEventCoupling o₁ o₂)
    (D : AdversaryComp Op O Bool) (s : B.jointState) :
    (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D (B.proj₁ s)).map Prod.fst) -
     Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D (B.proj₂ s)).map Prod.fst)).abs ≤
    Dist.probEvent (B.runJointLeft evalOp D s) (fun p => B.bad p.2) := by
  induction D generalizing s with
  | pure b =>
    simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.probBool_pure, Rat.abs]
    have hnn := Dist.probEvent_nonneg (B.runJointLeft evalOp (Comp.pure b) s) (fun p => B.bad p.2)
    grind
  | call q k ih =>
    cases q with
    | oracle q₁ =>
      by_cases hbs : B.bad s = true
      · rw [B.probBad_of_bad evalOp (Comp.call (AdversaryEffect.oracle q₁) k) s hbs]
        have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries (Comp.call (AdversaryEffect.oracle q₁) k) (B.proj₁ s)).map Prod.fst)
        have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries (Comp.call (AdversaryEffect.oracle q₁) k) (B.proj₁ s)).map Prod.fst)
        have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries (Comp.call (AdversaryEffect.oracle q₁) k) (B.proj₂ s)).map Prod.fst)
        have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries (Comp.call (AdversaryEffect.oracle q₁) k) (B.proj₂ s)).map Prod.fst)
        rw [rat_abs_le_iff]; grind
      · have hclean : B.bad s = false := by cases h : B.bad s <;> simp_all
        simp only [OracleReduction.evalAdversaryState, runJointLeft, Dist.map_bind, Dist.probBool_bind,
          Dist.probEvent, Dist.expect_bind]
        rw [← B.step_proj₁ q₁ s, ← B.step_proj₂ q₁ s, Dist.expect_map, Dist.expect_map, ← Dist.expect_sub]
        have htri := Dist.abs_expect_le (B.step q₁ s) (fun t =>
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (k t.1) (B.proj₁ t.2.2)).map Prod.fst) -
          Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (k t.2.1) (B.proj₂ t.2.2)).map Prod.fst))
        -- Pointwise comparison on support of `B.step q₁ s`!
        have hstep_le : (B.step q₁ s).expect (fun t =>
            (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (k t.1) (B.proj₁ t.2.2)).map Prod.fst) -
             Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (k t.2.1) (B.proj₂ t.2.2)).map Prod.fst)).abs) ≤
            (B.step q₁ s).expect (fun t =>
              Dist.probEvent (B.runJointLeft evalOp (k t.1) t.2.2) (fun p => B.bad p.2)) := by
          -- Use `bind_congr_support` via an auxiliary difference distribution or direct support induction
          rcases (B.step q₁ s).isFiniteDist with ⟨e, hnn, _, hexp⟩
          rw [hexp, hexp, rawExpect, rawExpect]
          apply sumRat_le_sumRat
          intro p hp
          by_cases hw : p.2 = 0
          · simp [hw]
          · have hsup : Dist.inSupport p.1 (B.step q₁ s) := by
              intro g hg hzero
              rw [hexp, rawExpect] at hzero
              have hterm := sumRat_eq_zero_of_nonneg e (fun q => q.2 * g q.1)
                (fun q hq => Rat.mul_nonneg (hnn q hq) (hg q.1)) hzero p hp
              exact rat_eq_zero_of_mul_eq_zero hterm hw
            have hpt : (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (k p.1.1) (B.proj₁ p.1.2.2)).map Prod.fst) -
                Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1.2.1) (B.proj₂ p.1.2.2)).map Prod.fst)).abs ≤
                Dist.probEvent (B.runJointLeft evalOp (k p.1.1) p.1.2.2) (fun r => B.bad r.2) := by
              cases hbt : B.bad p.1.2.2
              · have hout := B.identical_until_bad q₁ s p.1 hclean hsup hbt
                rw [← hout]
                exact ih p.1.1 p.1.2.2
              · rw [B.probBad_of_bad evalOp (k p.1.1) p.1.2.2 hbt]
                have h1 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₁.queries (k p.1.1) (B.proj₁ p.1.2.2)).map Prod.fst)
                have h2 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₁.queries (k p.1.1) (B.proj₁ p.1.2.2)).map Prod.fst)
                have h3 := Dist.probBool_nonneg ((OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1.2.1) (B.proj₂ p.1.2.2)).map Prod.fst)
                have h4 := Dist.probBool_le_one ((OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1.2.1) (B.proj₂ p.1.2.2)).map Prod.fst)
                rw [rat_abs_le_iff]; grind
            have hp0 := hnn p hp
            have hdiff : 0 ≤ p.2 * (Dist.probEvent (B.runJointLeft evalOp (k p.1.1) p.1.2.2) (fun r => B.bad r.2) -
                (Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (k p.1.1) (B.proj₁ p.1.2.2)).map Prod.fst) -
                 Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (k p.1.2.1) (B.proj₂ p.1.2.2)).map Prod.fst)).abs) :=
              Rat.mul_nonneg hp0 (by grind)
            grind
        unfold Dist.probEvent at hstep_le
        grind
    | rand r =>
      simp only [OracleReduction.evalAdversaryState, runJointLeft, Dist.map_bind, Dist.probBool_bind,
        Dist.probEvent, Dist.expect_bind]
      rw [← Dist.expect_sub]
      have htri := Dist.abs_expect_le (RandSpec.toDist r) (fun x : RandSpec r =>
        Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries (k x) (B.proj₁ s)).map Prod.fst) -
        Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries (k x) (B.proj₂ s)).map Prod.fst))
      have hmono := Dist.expect_mono (RandSpec.toDist r) _ _ (fun x : RandSpec r => ih x s)
      unfold Dist.probEvent at hmono
      grind
    | op p => exact ih (evalOp p) s

/-- **Fundamental Lemma of Game Playing**:
For every adversary `D`, `unsignedAdvantage evalOp D o₁ o₂ ≤ B.probBad evalOp D`. -/
theorem BadEventCoupling.fundamental {I OpI : Type} {O : OracleSpec I} {Op : OracleSpec OpI}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O} (B : BadEventCoupling o₁ o₂)
    (D : AdversaryComp Op O Bool) :
    unsignedAdvantage evalOp D o₁ o₂ ≤ B.probBad evalOp D := by
  unfold unsignedAdvantage signedAdvantage BadEventCoupling.probBad
  simp only [AdversaryComp.run, AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate,
    Dist.map_bind, Dist.probBool_bind, Dist.probEvent, Dist.expect_bind]
  rw [← B.init_proj₁, ← B.init_proj₂, Dist.expect_map, Dist.expect_map, ← Dist.expect_sub]
  have htri := Dist.abs_expect_le B.init (fun s : B.jointState =>
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₁.queries D (B.proj₁ s)).map Prod.fst) -
    Dist.probBool ((OracleReduction.evalAdversaryState evalOp o₂.queries D (B.proj₂ s)).map Prod.fst))
  have hmono := Dist.expect_mono B.init _ _ (fun s => B.fundamental_core evalOp D s)
  unfold Dist.probEvent at hmono
  grind

/-- Derive a constructive `UntilBadSpec` from a `BadEventCoupling` plus a proof that
the explicit extractor `r_ext` wins `W` at least whenever `bad` triggers. -/
theorem untilBadSpec_of_coupling {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ : Type}
    (evalOp : OpEval Op) {o₁ o₂ : OracleImpl O₂} (B : BadEventCoupling o₁ o₂)
    (q_b : ENat) (W : WinGame O₁ Out₁) (r_ext : WinReduction Op O₁ O₂ Out₁ Bool)
    (hextract : ∀ (D : AdversaryComp Op O₂ Bool), AdversaryQueryLe q_b D →
      B.probBad evalOp D ≤ winProbability evalOp (r_ext.applyToAdversary D) W) :
    UntilBadSpec evalOp o₁ o₂ q_b W r_ext := by
  intro D hD
  have h1 := B.fundamental evalOp D
  have h2 := hextract D hD
  grind

end ConstructiveReductions
