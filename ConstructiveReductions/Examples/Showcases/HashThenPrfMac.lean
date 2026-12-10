import ConstructiveReductions.Examples.Defs.Hash

/-!
# Showcase 1 (Bernstein–Lange Appendix B.7): EUF-CMA of `E_k ∘ H` for Fixed Hash `H`

Formalizes the centerpiece constructive security reduction of Bernstein & Lange (ePrint 2012/318,
Appendix B.7): authenticating a message `m` via `F.eval k (H.eval m)` for a **fixed unkeyed
hash function** `H : FixedHash Msg Digest` and a PRF `F : PRF Key Digest Tag`.

Unlike asymptotic/keyed-hash reductions that fail against precomputation on a fixed hash function
(such as SHA-256), our constructive proof compiles any EUF-CMA forger `A` into **two explicit,
0-axiom computable attack programs**:
1. `hashMac_prf_red : WinReduction Op (PRFSpec Digest Tag) (singleSpec Msg Tag) Bool (Msg × Tag)`
   — a PRF distinguisher against `F`, and
2. `hashMac_cr_red : WinReduction Op EmptySpec (singleSpec Msg Tag) (Msg × Msg) (Msg × Tag)`
   — a standalone **fixed-hash collision finder** outputting `(m₁, m₂)` with `m₁ ≠ m₂ ∧ H m₁ = H m₂`!

Proves the exact concrete security bound:
`winProbability A (EUFCMAGame (hashThenPrfMac F H)) ≤ unsignedAdvantage (hashMac_prf_red A) F RF + winProbability (hashMac_cr_red A) (CR H) + 1 / |Tag|`.
-/

namespace ConstructiveReductions.Examples

section HashThenPrfMac

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Explicit 0-`Classical.choice` PRF distinguisher extracted from a forger `A` against `E_k ∘ H`:
- Simulates the signing oracle by hashing each queried message `m` with `H` and forwarding to `F`/`RF`,
  recording all queried messages in its local list `qs`.
- On forgery output `(m*, t*)`: if `m* ∈ qs` returns `false`; otherwise queries `F`/`RF` at `H(m*)`
  and checks whether the returned tag equals `t*`! -/
def hashMac_prf_red {Msg Digest Tag : Type} [DecidableEq Msg] [DecidableEq Tag]
    (H : FixedHash Msg Digest) :
    WinReduction Op (PRFSpec Digest Tag) (singleSpec Msg Tag) Bool (Msg × Tag) where
  red :=
    { stateType := List Msg
      initialState := Comp.pure []
      queries m :=
        ReductionComp.get.bind fun qs =>
        (ReductionComp.set (m :: qs)).bind fun _ =>
        ReductionComp.query (H.eval m) }
  finalize out qs :=
    if out.1 ∈ qs then Comp.pure false
    else (AdversaryComp.query (H.eval out.1)).bind fun t' => Comp.pure (decide (t' = out.2))

/-- Scan a message log for a message `m ≠ m*` colliding with `m*` under `H`. -/
def findCollision {Msg Digest : Type} [DecidableEq Msg] [DecidableEq Digest]
    (H : FixedHash Msg Digest) (mStar : Msg) : List Msg → Option Msg
  | [] => none
  | m :: rest =>
    if m ≠ mStar ∧ H.eval m = H.eval mStar then some m
    else findCollision H mStar rest

theorem findCollision_spec {Msg Digest : Type} [DecidableEq Msg] [DecidableEq Digest]
    (H : FixedHash Msg Digest) (mStar : Msg) (qs : List Msg) :
    (∀ m, findCollision H mStar qs = some m → m ∈ qs ∧ m ≠ mStar ∧ H.eval m = H.eval mStar) ∧
    (findCollision H mStar qs = none → ∀ m ∈ qs, m = mStar ∨ H.eval m ≠ H.eval mStar) := by
  induction qs with
  | nil => simp [findCollision]
  | cons a rest ih =>
    constructor
    · intro m hm
      simp only [findCollision] at hm
      split at hm
      · next hcond =>
        injection hm with hma; subst hma
        exact ⟨by simp, hcond.1, hcond.2⟩
      · rcases ih.1 m hm with ⟨hmem, hne, heq⟩
        exact ⟨by simp [hmem], hne, heq⟩
    · intro hnone m hmem
      simp only [findCollision] at hnone
      split at hnone
      · cases hnone
      · next hnot =>
        rcases List.mem_cons.mp hmem with rfl | hrest
        · by_cases heq : m = mStar
          · left; exact heq
          · right; intro hh; exact hnot ⟨heq, hh⟩
        · exact ih.2 hnone m hrest

/-- Explicit 0-`Classical.choice` fixed-hash collision finder extracted from a forger `A` against
`E_k ∘ H`: simulates the ideal `RF ∘ H` signing oracle locally using `ReductionComp.sample Tag`, then scans
the queried message log for a collision `(m, m*)` with `A`'s forgery message `m*`! -/
def hashMac_cr_red {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [ComputableSample Tag]
    (H : FixedHash Msg Digest) :
    WinReduction Op EmptySpec (singleSpec Msg Tag) (Msg × Msg) (Msg × Tag) where
  red :=
    { stateType := RFTable Digest Tag × List Msg
      initialState := Comp.pure ([], [])
      queries m :=
        let d := H.eval m
        ReductionComp.get.bind fun st =>
        match RFTable.lookup st.1 d with
        | some t =>
          (ReductionComp.set (st.1, m :: st.2)).bind fun _ =>
          Comp.pure t
        | none =>
          (ReductionComp.sample Tag).bind fun t =>
          (ReductionComp.set ((d, t) :: st.1, m :: st.2)).bind fun _ =>
          Comp.pure t }
  finalize out st :=
    match findCollision H out.1 st.2 with
    | some m => Comp.pure (m, out.1)
    | none   => Comp.pure (out.1, out.1)

#audit_constructive hashMac_prf_red
#audit_constructive hashMac_cr_red

/-- Ideal `RF ∘ H` oracle + forgery winning condition:
runs `A` with lazy `RF(H(·))` signing oracle; `A` wins if `m* ∉ qs` and querying `RF` at
`H(m*)` produces `t*`! -/
private def idealHashMacDist {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [DecidableEq Tag] [ComputableSample Tag]
    (H : FixedHash Msg Digest) (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) :
    Dist Bool :=
  AdversaryComp.run evalOp ((hashMac_prf_red (Op := Op) H).applyToAdversary A)
    (PRF.randomFunctionOracle Digest Tag)

/-- Generic helper: running `r.applyToAdversary A` against `o` equals running `A` against
`r.red.apply evalOp o` and then running `r.finalize` on the resulting output & states. -/
private theorem runWithState_winRed {I₁ I₂ Out₁ Out₂ : Type}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (r : WinReduction Op O₁ O₂ Out₁ Out₂) (o : OracleImpl O₁) (A : AdversaryComp Op O₂ Out₂) :
    AdversaryComp.runWithState evalOp (r.applyToAdversary A) o =
    (AdversaryComp.runWithState evalOp A (r.red.apply evalOp o)).bind fun p =>
      OracleReduction.evalAdversaryState evalOp o.queries (r.finalize p.1 p.2.1) p.2.2 := by
  rw [OracleReduction.goodDoubleAction_withState]
  dsimp only [OracleReduction.apply]
  rw [Dist.bind_map]
  unfold WinReduction.applyToAdversary AdversaryComp.runWithState
  simp only [← OracleReduction.evalAdversaryState_eq_simulate, OracleReduction.evalAdversaryState_bind,
    Dist.bind_assoc]

/-- Helper 1: running `hashMac_prf_red H |>.applyToAdversary A` against `F.realOracle` outputs `true`
with probability **EXACTLY** `winProbability evalOp A (EUFCMAGame (hashThenPrfMac F H))`! -/
private theorem hashMac_prf_real_eq {Key Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Tag] [ComputableSample Key]
    (F : PRF Key Digest Tag) (H : FixedHash Msg Digest)
    (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) :
    Dist.probBool (AdversaryComp.run evalOp ((hashMac_prf_red (Op := Op) H).applyToAdversary A) F.realOracle) =
    winProbability evalOp A (EUFCMAGame (hashThenPrfMac F H)) := by
  unfold AdversaryComp.run winProbability EUFCMAGame hashThenPrfMac MAC.ofFn
  rw [runWithState_winRed]
  have hrun : AdversaryComp.runWithState evalOp A ((hashMac_prf_red (Op := Op) H).red.apply evalOp F.realOracle) =
      (AdversaryComp.runWithState evalOp A (MAC.ofFn (fun k m => F.eval k (H.eval m))).signOracle).map
        (fun p => (p.1, (p.2.2, p.2.1))) := by
    have hcore : ∀ (c : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) (qs : List Msg) (k : Key),
        OracleReduction.evalAdversaryState evalOp ((hashMac_prf_red (Op := Op) H).red.apply evalOp F.realOracle).queries
          c (qs, k) =
        (OracleReduction.evalAdversaryState evalOp
          (MAC.ofFn (fun k m => F.eval k (H.eval m))).signOracle.queries c (k, qs)).map
          (fun p => (p.1, (p.2.2, p.2.1))) := by
      intro c
      induction c with
      | pure out => intro qs k; rfl
      | call i cont ih =>
        intro qs k
        cases i with
        | oracle m =>
          simp only [OracleReduction.evalAdversaryState, OracleReduction.apply, hashMac_prf_red,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
            PRF.realOracle, MAC.signOracle, MAC.ofFn, Dist.pure_bind, Dist.map_pure]
          exact ih (F.eval k (H.eval m)) (m :: qs) k
        | rand rd =>
          simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
          apply congrArg (Dist.bind (RandSpec.toDist rd))
          funext x; exact ih x qs k
        | op p => exact ih (evalOp p) qs k
    simp only [AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
    dsimp only [OracleReduction.apply, hashMac_prf_red, PRF.realOracle, MAC.signOracle]
    simp only [evalAdversaryState_pure, Dist.bind_assoc, Dist.pure_bind, Dist.bind_map, Dist.map_bind]
    apply congrArg (Dist.bind (ComputableSample.uniformDist Key))
    funext k
    exact hcore A [] k
  rw [hrun]
  dsimp only [OracleReduction.apply, MAC.signOracle, PRF.realOracle, hashMac_prf_red]
  rw [Dist.bind_map, Dist.map_bind]
  unfold Dist.probBool Dist.probEvent
  rw [Dist.expect_bind]
  apply congrArg (Dist.expect _)
  funext ⟨⟨mStar, tStar⟩, ⟨k, qs⟩⟩
  dsimp only [hashMac_prf_red]
  by_cases hmem : mStar ∈ qs
  · simp [hmem, Dist.expect_pure]
  · simp [hmem, OracleReduction.evalAdversaryState_bind, evalAdversaryState_query,
      evalAdversaryState_pure, Dist.pure_bind, Dist.map_pure, Dist.expect_pure]

/-- Helper 2: Exact probability of hitting any fixed `t* : Tag` with a fresh uniform draw from `Tag`
is `1 / ComputableSample.card Tag`! -/
private theorem uniformDist_hit_eq {Tag : Type} [DecidableEq Tag] [s : ComputableSample Tag]
    (tStar : Tag) :
    Dist.probBool ((ComputableSample.uniformDist Tag).map fun t' => decide (t' = tStar)) =
    (1 : Rat) / (s.card : Rat) := by
  unfold Dist.probBool ComputableSample.uniformDist
  rw [Dist.map_map, Dist.expect_map, Dist.expect_uniformFin]
  have hsum : sumRat ((List.finRange s.card).map fun i =>
        if decide (s.decode i = tStar) = true then (1 : Rat) else 0) = 1 := by
    have hkr := sumRat_kronecker (List.finRange s.card) (List.nodup_finRange s.card)
      (s.encode tStar) (List.mem_finRange _)
      (fun i => if decide (s.decode i = tStar) = true then (1 : Rat) else 0)
      (fun i hne => by
        have hnd : s.decode i ≠ tStar := fun heq => hne (by
          have := congrArg s.encode heq
          simpa [s.left_inv] using this)
        simp [hnd])
    rw [hkr]
    simp [s.right_inv]
  rw [hsum]

/-- Helper 3: Invariant on `RFTable` built by `hashMac_cr_red`: every digest in `tbl` is the hash
of some message in `qs` (`∀ d, (RFTable.lookup tbl d).isSome → ∃ m ∈ qs, H.eval m = d`)! -/
private def TableMatchesLog {Msg Digest Tag : Type} [DecidableEq Digest]
    (H : FixedHash Msg Digest) (tbl : RFTable Digest Tag) (qs : List Msg) : Prop :=
  ∀ d, (RFTable.lookup tbl d).isSome → ∃ m ∈ qs, H.eval m = d

/-- Helper 4: Running `hashMac_prf_red H` against `PRF.randomFunctionOracle` produces the exact
same joint distribution over `((m*, t*), (tbl, qs))` as running `hashMac_cr_red H` against
`emptyOracleImpl`, AND every state in its support satisfies `TableMatchesLog H tbl qs`! -/
private theorem hashMac_ideal_bound {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [DecidableEq Tag] [s : ComputableSample Tag]
    (H : FixedHash Msg Digest) (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) :
    Dist.probBool (idealHashMacDist (evalOp := evalOp) H A) ≤
    winProbability evalOp ((hashMac_cr_red (Op := Op) H).applyToAdversary A) (CollisionResistanceGame H) +
    (1 : Rat) / (s.card : Rat) := by
  let dJoint : Dist ((Msg × Tag) × (RFTable Digest Tag × List Msg)) :=
    (AdversaryComp.runWithState evalOp A ((hashMac_cr_red (Op := Op) H).red.apply evalOp emptyOracleImpl)).map
      (fun p => (p.1, p.2.1))
  have hSame : (AdversaryComp.runWithState evalOp A
        ((hashMac_prf_red (Op := Op) H).red.apply evalOp (PRF.randomFunctionOracle Digest Tag))).map
        (fun p => (p.1, (p.2.2, p.2.1))) = dJoint := by
    have hcore : ∀ (c : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag))
        (tbl : RFTable Digest Tag) (qs : List Msg),
        (OracleReduction.evalAdversaryState evalOp
          ((hashMac_prf_red (Op := Op) H).red.apply evalOp (PRF.randomFunctionOracle Digest Tag)).queries
          c (qs, tbl)).map (fun p => (p.1, (p.2.2, p.2.1))) =
        (OracleReduction.evalAdversaryState evalOp
          ((hashMac_cr_red (Op := Op) H).red.apply evalOp emptyOracleImpl).queries
          c ((tbl, qs), ())).map (fun p => (p.1, p.2.1)) := by
      intro c
      induction c with
      | pure out => intro tbl qs; rfl
      | call i cont ih =>
        intro tbl qs
        cases i with
        | oracle m =>
          simp only [OracleReduction.evalAdversaryState, OracleReduction.apply, hashMac_prf_red,
            hashMac_cr_red, evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
            PRF.randomFunctionOracle, Dist.pure_bind]
          cases hlk : RFTable.lookup tbl (H.eval m) with
          | some t =>
            simp only [evalReduction_bind, evalReduction_set, evalReduction_pure, Dist.pure_bind, Dist.map_pure]
            exact ih t tbl (m :: qs)
          | none =>
            simp only [evalReduction_bind, evalReduction_sample, evalReduction_set, evalReduction_pure,
              Dist.pure_bind, Dist.map_map, Dist.bind_map, Dist.map_bind, Dist.bind_assoc]
            apply congrArg (Dist.bind (ComputableSample.uniformDist Tag))
            funext t
            exact ih t ((H.eval m, t) :: tbl) (m :: qs)
        | rand rd =>
          simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
          apply congrArg (Dist.bind (RandSpec.toDist rd))
          funext x; exact ih x tbl qs
        | op p => exact ih (evalOp p) tbl qs
    dsimp only [dJoint]
    simp only [AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
    dsimp only [OracleReduction.apply, hashMac_prf_red, hashMac_cr_red,
      PRF.randomFunctionOracle, emptyOracleImpl]
    simp only [evalAdversaryState_pure, Dist.pure_bind]
    exact hcore A [] []
  -- Step B: Prove `TableMatchesLog H tbl qs` holds on the entire support of `dJoint`!
  have hInv : ∀ (c : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag))
      (tbl : RFTable Digest Tag) (qs : List Msg),
      TableMatchesLog H tbl qs →
      ∀ (f g : ((Msg × Tag) × (RFTable Digest Tag × List Msg)) → Rat),
        (∀ p, TableMatchesLog H p.2.1 p.2.2 → f p ≤ g p) →
        ((OracleReduction.evalAdversaryState evalOp
          ((hashMac_cr_red (Op := Op) H).red.apply evalOp emptyOracleImpl).queries
          c ((tbl, qs), ())).map (fun p => (p.1, p.2.1))).expect f ≤
        ((OracleReduction.evalAdversaryState evalOp
          ((hashMac_cr_red (Op := Op) H).red.apply evalOp emptyOracleImpl).queries
          c ((tbl, qs), ())).map (fun p => (p.1, p.2.1))).expect g := by
    intro c
    induction c with
    | pure out =>
      intro tbl qs htbl f g hfg
      simp only [OracleReduction.evalAdversaryState, Dist.map_pure, Dist.expect_pure]
      exact hfg (out, (tbl, qs)) htbl
    | call i cont ih =>
      intro tbl qs htbl f g hfg
      cases i with
      | oracle m =>
        simp only [OracleReduction.evalAdversaryState, OracleReduction.apply, hashMac_cr_red,
          evalReduction_bind, evalReduction_get, Dist.pure_bind]
        cases hlk : RFTable.lookup tbl (H.eval m) with
        | some t =>
          simp only [evalReduction_bind, evalReduction_set, evalReduction_pure, Dist.pure_bind]
          have htbl' : TableMatchesLog H tbl (m :: qs) := fun d hd => by
            rcases htbl d hd with ⟨m', hm', heq⟩
            exact ⟨m', by simp [hm'], heq⟩
          exact ih t tbl (m :: qs) htbl' f g hfg
        | none =>
          simp only [evalReduction_bind, evalReduction_sample, evalReduction_set, evalReduction_pure,
            Dist.pure_bind, Dist.bind_map, Dist.map_bind, Dist.expect_bind]
          apply Dist.expect_mono
          intro t
          have htbl' : TableMatchesLog H ((H.eval m, t) :: tbl) (m :: qs) := fun d hd => by
            simp only [RFTable.lookup] at hd
            by_cases hdeq : d = H.eval m
            · exact ⟨m, by simp, hdeq.symm⟩
            · simp only [hdeq, ↓reduceIte] at hd
              rcases htbl d hd with ⟨m', hm', heq⟩
              exact ⟨m', by simp [hm'], heq⟩
          exact ih t ((H.eval m, t) :: tbl) (m :: qs) htbl' f g hfg
      | rand rd =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind, Dist.expect_bind]
        apply Dist.expect_mono
        intro x; exact ih x tbl qs htbl f g hfg
      | op p => exact ih (evalOp p) tbl qs htbl f g hfg
  -- Step C: Rewrite LHS (`probBool idealHashMacDist`) and RHS (`winProbability CR + 1/|Tag|`) as
  -- expectations over `dJoint`!
  let fIdeal : ((Msg × Tag) × (RFTable Digest Tag × List Msg)) → Rat := fun ⟨⟨mStar, tStar⟩, ⟨tbl, qs⟩⟩ =>
    if mStar ∈ qs then 0
    else match RFTable.lookup tbl (H.eval mStar) with
      | some t' => if decide (t' = tStar) = true then 1 else 0
      | none    => (1 : Rat) / (s.card : Rat)
  let fCR : ((Msg × Tag) × (RFTable Digest Tag × List Msg)) → Rat := fun ⟨⟨mStar, _⟩, ⟨_, qs⟩⟩ =>
    match findCollision H mStar qs with
    | some _ => 1
    | none   => 0
  have hLHS : Dist.probBool (idealHashMacDist (evalOp := evalOp) H A) = dJoint.expect fIdeal := by
    unfold idealHashMacDist AdversaryComp.run
    rw [runWithState_winRed, Dist.map_bind, Dist.probBool_bind, ← hSame]
    dsimp only [OracleReduction.apply, hashMac_prf_red, PRF.randomFunctionOracle]
    rw [Dist.expect_map]
    apply congrArg (Dist.expect _)
    funext ⟨⟨mStar, tStar⟩, ⟨qs, tbl⟩⟩
    dsimp only [hashMac_prf_red, fIdeal]
    by_cases hmem : mStar ∈ qs
    · simp only [hmem, ↓reduceIte, evalAdversaryState_pure, Dist.map_pure, Dist.probBool_pure]; rfl
    · simp only [hmem, ↓reduceIte, OracleReduction.evalAdversaryState_bind, evalAdversaryState_query,
        evalAdversaryState_pure]
      cases hlk : RFTable.lookup tbl (H.eval mStar) with
      | some t' =>
        simp only [Dist.pure_bind, Dist.map_pure, Dist.probBool, Dist.expect_pure]
      | none =>
        simp only [Dist.bind_map, Dist.map_bind, Dist.map_pure]
        have hm : ((ComputableSample.uniformDist Tag).bind fun t' =>
            Dist.pure (decide (t' = tStar))) =
            (ComputableSample.uniformDist Tag).map fun t' => decide (t' = tStar) := rfl
        rw [hm, uniformDist_hit_eq tStar]
  have hRHS : winProbability evalOp ((hashMac_cr_red (Op := Op) H).applyToAdversary A) (CollisionResistanceGame H) =
      dJoint.expect fCR := by
    unfold winProbability CollisionResistanceGame Dist.probEvent
    rw [runWithState_winRed, Dist.expect_bind]
    dsimp only [dJoint]
    rw [Dist.expect_map]
    apply congrArg (Dist.expect _)
    funext ⟨⟨mStar, tStar⟩, ⟨⟨tbl, qs⟩, u⟩⟩
    dsimp only [hashMac_cr_red, fCR]
    cases hfc : findCollision H mStar qs with
    | some m =>
      have ⟨_, hne, heq⟩ := (findCollision_spec H mStar qs).1 m hfc
      simp [evalAdversaryState_pure, Dist.expect_pure, hne, heq]
    | none =>
      simp [evalAdversaryState_pure, Dist.expect_pure]
  rw [hLHS, hRHS, ← Dist.expect_const dJoint ((1 : Rat) / (s.card : Rat)), ← Dist.expect_add]
  dsimp only [dJoint]
  simp only [AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
  dsimp only [OracleReduction.apply, hashMac_cr_red, emptyOracleImpl]
  simp only [evalAdversaryState_pure, Dist.pure_bind]
  refine hInv A [] [] (fun d hd => by simp [RFTable.lookup] at hd) fIdeal
    (fun p => fCR p + (1 : Rat) / (s.card : Rat)) ?_
  intro ⟨⟨mStar, tStar⟩, ⟨tbl, qs⟩⟩ htbl
  dsimp only [fIdeal, fCR]
  have hcardPos : (0 : Rat) ≤ (1 : Rat) / (s.card : Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (rat_inv_nonneg (rat_natCast_nonneg s.card))
  by_cases hmem : mStar ∈ qs
  · simp only [hmem, ↓reduceIte]
    cases findCollision H mStar qs <;> grind
  · simp only [hmem, ↓reduceIte]
    cases hlk : RFTable.lookup tbl (H.eval mStar) with
    | none =>
      cases findCollision H mStar qs <;> grind
    | some t' =>
      have hex : ∃ m ∈ qs, H.eval m = H.eval mStar := htbl (H.eval mStar) (by simp [hlk])
      cases hfc : findCollision H mStar qs with
      | some m =>
        split <;> grind
      | none =>
        exfalso
        rcases hex with ⟨m, hm, heq⟩
        rcases (findCollision_spec H mStar qs).2 hfc m hm with rfl | hne
        · exact hmem hm
        · exact hne heq

/-- **Bernstein–Lange B.7 Master Theorem (`hashThenPrfMac_eufcma_security`)**:
For ANY fixed unkeyed hash function `H : FixedHash Msg Digest`, ANY PRF `F : PRF Key Digest Tag`,
and ANY EUF-CMA forger `A`:
`winProbability A (EUFCMAGame (hashThenPrfMac F H))`
`≤ unsignedAdvantage (hashMac_prf_red H |>.applyToAdversary A) F.realOracle (PRF.randomFunctionOracle Digest Tag)`
`+ winProbability (hashMac_cr_red H |>.applyToAdversary A) (CollisionResistanceGame H)`
`+ 1 / |Tag|`!

Every term on the right-hand side is witnessed by an explicit 0-`Classical.choice` attack program! -/
theorem hashThenPrfMac_eufcma_security {Key Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [DecidableEq Tag]
    [ComputableSample Key] [s : ComputableSample Tag]
    (F : PRF Key Digest Tag) (H : FixedHash Msg Digest)
    (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) :
    winProbability evalOp A (EUFCMAGame (hashThenPrfMac F H)) ≤
    unsignedAdvantage evalOp ((hashMac_prf_red (Op := Op) H).applyToAdversary A)
      F.realOracle (PRF.randomFunctionOracle Digest Tag) +
    winProbability evalOp ((hashMac_cr_red (Op := Op) H).applyToAdversary A) (CollisionResistanceGame H) +
    (1 : Rat) / (s.card : Rat) := by
  have hReal := hashMac_prf_real_eq (evalOp := evalOp) F H A
  have hIdeal := hashMac_ideal_bound (evalOp := evalOp) H A
  have hDiff : Dist.probBool (AdversaryComp.run evalOp ((hashMac_prf_red (Op := Op) H).applyToAdversary A) F.realOracle) -
      Dist.probBool (idealHashMacDist (evalOp := evalOp) H A) ≤
      unsignedAdvantage evalOp ((hashMac_prf_red (Op := Op) H).applyToAdversary A)
        F.realOracle (PRF.randomFunctionOracle Digest Tag) :=
    rat_le_abs _
  grind

/-- Helper: `winProbability` of `A` in the collision-extraction game equals `winProbability (hashMac_cr_red A) (CR H)`. -/
private def idealCollisionWinGame {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [ComputableSample Tag]
    (H : FixedHash Msg Digest) : WinGame (singleSpec Msg Tag) (Msg × Tag) where
  impl := (hashMac_cr_red (Op := Op) H).red.apply evalOp emptyOracleImpl
  win out st :=
    match findCollision H out.1 st.1.2 with
    | some _ => true
    | none   => false

private theorem idealCollisionWinGame_eq {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [ComputableSample Tag]
    (H : FixedHash Msg Digest) (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) :
    winProbability evalOp A (idealCollisionWinGame (evalOp := evalOp) H) =
    winProbability evalOp ((hashMac_cr_red (Op := Op) H).applyToAdversary A) (CollisionResistanceGame H) := by
  unfold winProbability idealCollisionWinGame CollisionResistanceGame Dist.probEvent
  rw [runWithState_winRed]
  dsimp only [OracleReduction.apply, hashMac_cr_red, emptyOracleImpl]
  rw [Dist.expect_bind]
  apply congrArg (Dist.expect _)
  funext ⟨out, ⟨st, u⟩⟩
  have haux : ∀ (opt : Option Msg),
      opt = findCollision H out.1 st.2 →
      (if (match opt with | some _ => true | none => false) = true then (1 : Rat) else 0) =
      (OracleReduction.evalAdversaryState evalOp emptyOracleImpl.queries
        (match opt with | some m => Comp.pure (m, out.1) | none => Comp.pure (out.1, out.1)) (u : emptyOracleImpl.stateType)).expect
        (fun a => if decide (a.1.1 ≠ a.1.2 ∧ H.eval a.1.1 = H.eval a.1.2) = true then (1 : Rat) else 0) := by
    intro opt hopt
    cases opt with
    | none => simp [OracleReduction.evalAdversaryState, Dist.expect_pure]
    | some m =>
      have ⟨_, hne, heq⟩ := (findCollision_spec H out.1 st.2).1 m hopt.symm
      simp [OracleReduction.evalAdversaryState, Dist.expect_pure, hne, heq]
  exact haux _ rfl

/-- Ideal `RF ∘ H` winning game: pre-samples an independent uniform tag `tFresh ← Tag` used
whenever `H(m*)` was never queried during signing! Its exact winning probability equals
`Dist.probBool (idealHashMacDist H A)`. -/
private def idealHashMacWinGame {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [DecidableEq Tag] [ComputableSample Tag]
    (H : FixedHash Msg Digest) : WinGame (singleSpec Msg Tag) (Msg × Tag) where
  impl :=
    { stateType := (RFTable Digest Tag × List Msg) × Tag
      initialState := (ComputableSample.uniformDist Tag).map (fun tFresh => (([], []), tFresh))
      queries m st :=
        let d := H.eval m
        match RFTable.lookup st.1.1 d with
        | some t => Dist.pure (t, ((st.1.1, m :: st.1.2), st.2))
        | none =>
          (ComputableSample.uniformDist Tag).map (fun t =>
            (t, (((d, t) :: st.1.1, m :: st.1.2), st.2))) }
  win out st :=
    if out.1 ∈ st.1.2 then false
    else match RFTable.lookup st.1.1 (H.eval out.1) with
      | some t' => decide (t' = out.2)
      | none    => decide (st.2 = out.2)

private theorem idealHashMacWinGame_eq {Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [DecidableEq Tag] [s : ComputableSample Tag]
    (H : FixedHash Msg Digest) (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)) :
    winProbability evalOp A (idealHashMacWinGame H) =
    Dist.probBool (idealHashMacDist (evalOp := evalOp) H A) := by
  have hfactor : ∀ (c : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag))
      (tbl : RFTable Digest Tag) (qs : List Msg) (tFresh : Tag),
      OracleReduction.evalAdversaryState evalOp (idealHashMacWinGame H).impl.queries c ((tbl, qs), tFresh) =
      (OracleReduction.evalAdversaryState evalOp
        ((hashMac_prf_red (Op := Op) H).red.apply evalOp (PRF.randomFunctionOracle Digest Tag)).queries
        c (qs, tbl)).map (fun p => (p.1, ((p.2.2, p.2.1), tFresh))) := by
    intro c
    induction c with
    | pure out => intro tbl qs tFresh; rfl
    | call i cont ih =>
      intro tbl qs tFresh
      cases i with
      | oracle m =>
        simp only [OracleReduction.evalAdversaryState, idealHashMacWinGame, OracleReduction.apply,
          hashMac_prf_red, evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
          PRF.randomFunctionOracle, Dist.pure_bind]
        cases hlk : RFTable.lookup tbl (H.eval m) with
        | some t =>
          simp only [Dist.pure_bind, Dist.map_pure]
          exact ih t tbl (m :: qs) tFresh
        | none =>
          simp only [Dist.map_map, Dist.bind_map, Dist.map_bind]
          apply congrArg (Dist.bind (ComputableSample.uniformDist Tag))
          funext t
          exact ih t ((H.eval m, t) :: tbl) (m :: qs) tFresh
      | rand rd =>
        simp only [OracleReduction.evalAdversaryState, Dist.map_bind]
        apply congrArg (Dist.bind (RandSpec.toDist rd))
        funext x; exact ih x tbl qs tFresh
      | op p => exact ih (evalOp p) tbl qs tFresh
  unfold winProbability idealHashMacDist AdversaryComp.run Dist.probEvent
  rw [runWithState_winRed, Dist.map_bind, Dist.probBool_bind]
  have hLHS : AdversaryComp.runWithState evalOp A (idealHashMacWinGame H).impl =
      (AdversaryComp.runWithState evalOp A
        ((hashMac_prf_red (Op := Op) H).red.apply evalOp (PRF.randomFunctionOracle Digest Tag))).bind
        (fun p => (ComputableSample.uniformDist Tag).map (fun tFresh => (p.1, ((p.2.2, p.2.1), tFresh)))) := by
    have h1 : (fun tFresh : Tag => OracleReduction.evalAdversaryState evalOp
          (idealHashMacWinGame H).impl.queries A (([], []), tFresh)) =
        (fun tFresh => (AdversaryComp.runWithState evalOp A
          ((hashMac_prf_red (Op := Op) H).red.apply evalOp (PRF.randomFunctionOracle Digest Tag))).map
          (fun p => (p.1, ((p.2.2, p.2.1), tFresh)))) := by
      funext tFresh
      simp only [AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
      dsimp only [OracleReduction.apply, hashMac_prf_red, PRF.randomFunctionOracle]
      simp only [evalAdversaryState_pure, Dist.pure_bind]
      exact hfactor A [] [] tFresh
    have hstep1 : AdversaryComp.runWithState evalOp A (idealHashMacWinGame H).impl =
        (ComputableSample.uniformDist Tag).bind (fun tFresh =>
          OracleReduction.evalAdversaryState evalOp (idealHashMacWinGame H).impl.queries A (([], []), tFresh)) := by
      simp only [AdversaryComp.runWithState, ← OracleReduction.evalAdversaryState_eq_simulate]
      exact Dist.bind_map _ _ _
    rw [hstep1, h1]
    exact dist_bind_map_comm (ComputableSample.uniformDist Tag)
      (AdversaryComp.runWithState evalOp A
        ((hashMac_prf_red (Op := Op) H).red.apply evalOp (PRF.randomFunctionOracle Digest Tag)))
      (fun tFresh p => (p.1, ((p.2.2, p.2.1), tFresh)))
  rw [hLHS]
  dsimp only [OracleReduction.apply, hashMac_prf_red, PRF.randomFunctionOracle, idealHashMacWinGame]
  rw [Dist.expect_bind]
  apply congrArg (Dist.expect _)
  funext ⟨⟨mStar, tStar⟩, ⟨qs, tbl⟩⟩
  rw [Dist.expect_map]
  dsimp only [idealHashMacWinGame, hashMac_prf_red]
  by_cases hmem : mStar ∈ qs
  · simp only [hmem, ↓reduceIte, evalAdversaryState_pure, Dist.map_pure, Dist.probBool_pure, Dist.expect_const]
  · simp only [hmem, ↓reduceIte, OracleReduction.evalAdversaryState_bind, evalAdversaryState_query,
      evalAdversaryState_pure]
    cases hlk : RFTable.lookup tbl (H.eval mStar) with
    | some t' =>
      simp only [Dist.pure_bind, Dist.map_pure, Dist.probBool, Dist.expect_pure]
      exact Dist.expect_const (ComputableSample.uniformDist Tag)
        (if decide (t' = tStar) = true then (1 : Rat) else 0)
    | none =>
      simp only [Dist.bind_map, Dist.map_bind, Dist.map_pure, Dist.probBool, Dist.expect_bind,
        Dist.expect_pure]

/-- Native `WinProof` packaging of the B.7 `E_k ∘ H` reduction!
Chains 3 steps:
1. `WinProof.hopInd` (`SecurePRF F`, via `hashMac_prf_red H`): `EUFCMAGame (E_k ∘ H)` → `idealHashMacWinGame H`
2. `WinProof.hopInd` (`ObsClose` with `δ = 1 / |Tag|`): `idealHashMacWinGame H` → `idealCollisionWinGame H`
3. `WinProof.winReduction` (`hashMac_cr_red H`): `idealCollisionWinGame H` → `CollisionResistanceGame H`! -/
def hashThenPrfMac_winProof {Key Msg Digest Tag : Type}
    [DecidableEq Msg] [DecidableEq Digest] [DecidableEq Tag]
    [ComputableSample Key] [s : ComputableSample Tag]
    (F : PRF Key Digest Tag) (H : FixedHash Msg Digest) :
    WinProof evalOp
      (IndAssumptions.single F.realOracle (PRF.randomFunctionOracle Digest Tag))
      (WinAssumptions.single (CollisionResistanceGame H))
      .top
      (EUFCMAGame (hashThenPrfMac F H)) :=
  let coinOracle (hit : Bool) : OracleImpl (singleSpec Unit Bool) :=
    OracleImpl.stateless (singleSpec Unit Bool) (fun _ =>
      if hit then (Dist.uniformFin s.card s.card_pos).map (fun i => decide (i.val = 0))
      else Dist.pure false)
  let coinToDist : WinReduction Op (singleSpec Unit Bool) (singleSpec Msg Tag) Bool (Msg × Tag) :=
    { red := OracleReduction.stateless Op (singleSpec Unit Bool) (singleSpec Msg Tag) (fun _ => ReductionComp.sample Tag)
      finalize := fun _ _ => AdversaryComp.query () }
  let hCoin : ObsClose (coinOracle true) (coinOracle false) (.ofNat 1) ((1 : Rat) / (s.card : Rat)) := by
    let C : StatisticalCoupling (coinOracle true) (coinOracle false) :=
      { good := fun _ _ => true
        init := Dist.pure ((), ())
        init_fst := rfl
        init_snd := rfl
        init_err := 0
        init_good := by simp [Dist.probEvent]
        step := fun _ _ _ =>
          (Dist.uniformFin s.card s.card_pos).map (fun i =>
            ((decide (i.val = 0), ()), (false, ())))
        step_fst := fun _ _ _ => by simp [coinOracle, OracleImpl.stateless, Dist.map_map]
        step_snd := fun _ _ _ => by simp [coinOracle, OracleImpl.stateless, Dist.map_map, dist_map_const]
        step_err := (1 : Rat) / (s.card : Rat)
        step_err_nonneg := by
          rw [Rat.div_def]
          exact Rat.mul_nonneg (by grind) (rat_inv_nonneg (rat_natCast_nonneg s.card))
        step_good := fun _ _ _ _ f _ hf1 hf0 => by
          dsimp only [coinOracle, OracleImpl.stateless] at f hf1 hf0 ⊢
          rw [Dist.expect_map, Dist.expect_uniformFin]
          have hkr := sumRat_kronecker (List.finRange s.card) (List.nodup_finRange s.card)
            ⟨0, s.card_pos⟩ (List.mem_finRange _)
            (fun i : Fin s.card => f ((decide (i.val = 0), ()), (false, ())))
            (fun i hne => by
              have hv : i.val ≠ 0 := fun h0 => hne (Fin.ext h0)
              exact hf0 _ (by simp [hv]) rfl)
          rw [hkr]
          have hle1 : f ((decide ((⟨0, s.card_pos⟩ : Fin s.card).val = 0), ()), (false, ())) ≤ 1 := hf1 _
          rw [Rat.div_def, Rat.div_def]
          have hinv : 0 ≤ ((s.card : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg s.card)
          have hdiff : 0 ≤ (1 - f ((decide ((⟨0, s.card_pos⟩ : Fin s.card).val = 0), ()), (false, ()))) *
              ((s.card : Rat))⁻¹ :=
            Rat.mul_nonneg (by grind) hinv
          grind }
    intro OpI' Op' evalOp' D' hD'
    have h := obsClose_of_statisticalCoupling C 1 evalOp' D' hD'
    dsimp only [C] at h
    have hsimp : (0 : Rat) + (1 : Nat) * ((1 : Rat) / (s.card : Rat)) = (1 : Rat) / (s.card : Rat) := by grind
    rw [hsimp] at h
    exact h
  let hCoinQ : ∀ (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)),
      AdversaryQueryLe (.ofNat 1) (coinToDist.applyToAdversary A) := by
    intro A
    unfold WinReduction.applyToAdversary OracleReduction.applyToAdversaryWithState coinToDist
    have h0 : ∀ {α : Type} (c : AdversaryComp Op (singleSpec Msg Tag) α),
        AdversaryQueryLe (.ofNat 0) (OracleReduction.lowerState
          ((OracleReduction.stateless Op (singleSpec Unit Bool) (singleSpec Msg Tag) (fun _ => ReductionComp.sample Tag)).liftAdversary c) ()) := by
      intro α c
      induction c with
      | pure a => exact Comp.QueryLe.pure _
      | call i k ih =>
        cases i with
        | oracle m =>
          dsimp only [OracleReduction.liftAdversary, OracleReduction.stateless, ReductionComp.sample]
          rw [OracleReduction.lowerState_bind]
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0) ?_ (fun p => ih p.1)
          exact Comp.QueryLe.callFree (AdversaryEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _)
        | rand rd =>
          exact Comp.QueryLe.callFree (AdversaryEffect.rand rd) _ rfl (fun x => ih x)
        | op p =>
          exact Comp.QueryLe.callFree (AdversaryEffect.op p) _ rfl (fun y => ih y)
    change AdversaryQueryLe (0 + 1) _
    refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1) (h0 A) (fun _ => ?_)
    change AdversaryQueryLe (0 + 1) _
    exact Comp.QueryLe.callCount (AdversaryEffect.oracle ()) _ rfl (fun _ => Comp.QueryLe.pure _)
  let hCoinVal : ∀ (A : AdversaryComp Op (singleSpec Msg Tag) (Msg × Tag)),
      unsignedAdvantage evalOp (coinToDist.applyToAdversary A) (coinOracle true) (coinOracle false) =
      (1 : Rat) / (s.card : Rat) := by
    intro A
    have hrun : ∀ hit, AdversaryComp.run evalOp (coinToDist.applyToAdversary A) (coinOracle hit) =
        if hit then (Dist.uniformFin s.card s.card_pos).map (fun i => decide (i.val = 0))
        else Dist.pure false := by
      intro hit
      unfold AdversaryComp.run
      rw [runWithState_winRed, Dist.map_bind]
      have hstep : (fun p : (Msg × Tag) × (coinToDist.red.stateType × (coinOracle hit).stateType) =>
            (OracleReduction.evalAdversaryState evalOp (coinOracle hit).queries (coinToDist.finalize p.1 p.2.1) p.2.2).map Prod.fst) =
          (fun _ => if hit then (Dist.uniformFin s.card s.card_pos).map (fun i => decide (i.val = 0))
            else Dist.pure false) := by
        funext p
        dsimp only [coinToDist]
        simp only [evalAdversaryState_query, coinOracle, OracleImpl.stateless, Dist.map_map]
        cases hit <;> simp
      dsimp only [OracleReduction.apply]
      rw [hstep, Dist.bind_const]
    unfold unsignedAdvantage signedAdvantage
    rw [hrun true, hrun false]
    simp only [↓reduceIte, Bool.false_eq_true]
    have hprobT : Dist.probBool ((Dist.uniformFin s.card s.card_pos).map (fun i => decide (i.val = 0))) =
        (1 : Rat) / (s.card : Rat) := by
      unfold Dist.probBool
      rw [Dist.expect_map, Dist.expect_uniformFin]
      have hkr := sumRat_kronecker (List.finRange s.card) (List.nodup_finRange s.card)
        ⟨0, s.card_pos⟩ (List.mem_finRange _)
        (fun i : Fin s.card => if decide (i.val = 0) = true then (1 : Rat) else 0)
        (fun i hne => by have : i.val ≠ 0 := fun h0 => hne (Fin.ext h0); simp [this])
      rw [hkr]; simp
    have hprobF : Dist.probBool (Dist.pure false) = 0 := by simp [Dist.probBool]
    rw [hprobT, hprobF]
    have hnn : (0 : Rat) ≤ (1 : Rat) / (s.card : Rat) := by
      rw [Rat.div_def]
      exact Rat.mul_nonneg (by grind) (rat_inv_nonneg (rat_natCast_nonneg s.card))
    have hsub : (1 : Rat) / (s.card : Rat) - 0 = (1 : Rat) / (s.card : Rat) := by grind
    rw [hsub]
    unfold Rat.abs
    grind
  WinProof.hopInd .top .top
    (EUFCMAGame (hashThenPrfMac F H))
    (idealHashMacWinGame H)
    F.realOracle (PRF.randomFunctionOracle Digest Tag)
    (hashMac_prf_red H)
    (fun A _ => Comp.QueryLe.top AdversaryEffect.isOracle _)
    (fun A _ => by
      rw [← hashMac_prf_real_eq (evalOp := evalOp) F H A, idealHashMacWinGame_eq (evalOp := evalOp) H A]
      exact rat_le_abs _)
    (IndProof.assumption () .top)
    (WinProof.hopInd .top (.ofNat 1)
      (idealHashMacWinGame H)
      (idealCollisionWinGame (evalOp := evalOp) H)
      (coinOracle true) (coinOracle false)
      coinToDist
      (fun A _ => hCoinQ A)
      (fun A _ => by
        rw [idealHashMacWinGame_eq (evalOp := evalOp) H A,
            idealCollisionWinGame_eq (evalOp := evalOp) H A, hCoinVal A]
        have h := hashMac_ideal_bound (evalOp := evalOp) H A
        grind)
      (IndProof.obsClose (.ofNat 1) ((1 : Rat) / (s.card : Rat))
        (by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (rat_inv_nonneg (rat_natCast_nonneg s.card)))
        hCoin)
      (WinProof.winReduction (hashMac_cr_red H) .top .top
        (CollisionResistanceGame H) (idealCollisionWinGame (evalOp := evalOp) H)
        (fun A _ => Comp.QueryLe.top AdversaryEffect.isOracle _)
        (fun A _ => by rw [idealCollisionWinGame_eq]; exact Rat.le_refl)
        (WinProof.winAssumption () .top)))

end HashThenPrfMac

end ConstructiveReductions.Examples
