import ConstructiveReductions.Examples.Defs.PRG
import ConstructiveReductions.Examples.Defs.PRF

/-!
# Case Study 9: Non-Constant-Depth GGM PRF from PRG (`GGMSecurePRF`)

Hopscotch's flagship proof: proves that the Goldreich–Goldwasser–Micali (GGM) tree construction
`ggmPRF G κ : PRF (BitVec l) (BitVec κ) (BitVec l)` is a secure PRF against any `q`-query
adversary assuming `G : PRG l l` is a secure length-doubling PRG:
1. **Multi-sample PRG from single-sample PRG** (`freshPRG_of_securePRG_proof`, weight `q`):
   `q`-step hybrid using `IndProof.longSequence` + `CorrectAbstractionBounded`.
2. **GGM PRF from multi-sample PRG** (`ggm_from_freshPRG_proof`, weight `κ`):
   `κ`-step non-constant-depth tree hybrid using `IndProof.longSequence κ`, lazy-to-eager root
   abstraction, and sibling-completion `by_rand_abstraction` (`fillTable`).
3. **End-to-End Composition** (`ggm_securePRF_proof` via `IndProof.subst`, weight `κ * q`):
   compiles to a single standalone 0-`Classical.choice` PRG distinguisher `ggm_prg_red` achieving
   `adv(D, GGM-PRF) ≤ (κ * q) * adv(ggm_prg_red D, PRG)`!
-/

namespace ConstructiveReductions.Examples

section GGM

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-! ### GGM Construction & Bit-List Prefix Helpers -/

/-- Extract the `κ` bits of `x : BitVec κ` from MSB to LSB as a `List Bool`. -/
def bitsOf (κ : Nat) (x : BitVec κ) : List Bool :=
  (List.finRange κ).map fun i => x.getMsbD i.val

theorem bitsOf_length (κ : Nat) (x : BitVec κ) : (bitsOf κ x).length = κ := by
  simp [bitsOf]

/-- `bitsOf κ` is injective: distinct `BitVec κ` have distinct bit lists. -/
theorem bitsOf_injective (κ : Nat) {x y : BitVec κ} (h : bitsOf κ x = bitsOf κ y) : x = y := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  have hget := congrArg (fun l => l[i]?) h
  have hxi : (bitsOf κ x)[i]? = some (x.getMsbD i) := by
    rw [List.getElem?_eq_getElem (by rw [bitsOf_length]; exact hi)]
    simp [bitsOf]
  have hyi : (bitsOf κ y)[i]? = some (y.getMsbD i) := by
    rw [List.getElem?_eq_getElem (by rw [bitsOf_length]; exact hi)]
    simp [bitsOf]
  rw [hxi, hyi] at hget
  injection hget

/-- One step down the GGM tree: expand `s` with `G` and take left (`false`) or right (`true`) half. -/
def ggmStep {l : Nat} (G : PRG l l) (s : BitVec l) (b : Bool) : BitVec l :=
  if b then (bitVecSplit (G.eval s)).2 else (bitVecSplit (G.eval s)).1

/-- Walk down the GGM tree from seed `s` following a list of branch bits `bs`. -/
def ggmWalk {l : Nat} (G : PRG l l) : BitVec l → List Bool → BitVec l
  | s, [] => s
  | s, b :: rest => ggmWalk G (ggmStep G s b) rest

/-- **GGM Pseudorandom Function** of input length `κ` built from `G : PRG l l`. -/
def ggmPRF {l : Nat} (G : PRG l l) (κ : Nat) : PRF (BitVec l) (BitVec κ) (BitVec l) where
  eval seed x := ggmWalk G seed (bitsOf κ x)

/-- Helper: `drop i bs = bs.getD i default :: drop (i + 1) bs` when `i < bs.length`. -/
theorem list_drop_eq_cons_getD {α : Type} [Inhabited α] (bs : List α) (i : Nat) (hi : i < bs.length) :
    bs.drop i = bs.getD i default :: bs.drop (i + 1) := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.drop_succ_cons, List.getD_cons_succ]
      exact ih k (by simp at hi; omega)

/-- Helper: `take (i + 1) bs = take i bs ++ [bs.getD i default]` when `i < bs.length`. -/
theorem list_take_succ_eq_append_getD {α : Type} [Inhabited α] (bs : List α) (i : Nat) (hi : i < bs.length) :
    bs.take (i + 1) = bs.take i ++ [bs.getD i default] := by
  induction bs generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.take_succ_cons, List.getD_cons_succ, List.cons_append]
      congr 1
      exact ih k (by simp at hi; omega)

/-! ### Part 1: Multi-Sample PRG (`freshRealOracle`) from Single-Sample PRG (`SecurePRG`) -/

/-- Hybrid oracle `F_k` (`k : Fin (q + 1)`) for multi-sample PRG:
first `k` queries draw uniform `BitVec (l + s)`, remaining queries draw `G.eval seed`. -/
def freshPRGHybrid {l s : Nat} (G : PRG l s) (q : Nat) (k : Fin (q + 1)) :
    OracleImpl (PRGSpec l s) where
  stateType := Nat
  initialState := Dist.pure 0
  queries _ cnt :=
    if cnt < k.val then
      (Dist.uniformBitVec (l + s)).map (fun y => (y, cnt + 1))
    else
      (Dist.uniformBitVec l).map (fun seed => (G.eval seed, cnt + 1))

/-- Explicit computable reduction for step `i : Fin q` from multi-sample PRG to single-sample PRG:
- queries `< i`: sample uniform `BitVec (l + s)` locally
- query `= i`: query the single-sample inner PRG oracle `()`
- queries `> i`: sample `seed ← BitVec l` locally and return `G.eval seed`. -/
def freshPRGStepRed {l s : Nat} (G : PRG l s) (q : Nat) (i : Fin q) :
    OracleReduction Op (PRGSpec l s) (PRGSpec l s) where
  stateType := Nat
  initialState := Comp.pure 0
  queries _ :=
    ReductionComp.get.bind fun cnt =>
    (ReductionComp.set (cnt + 1)).bind fun _ =>
    if cnt < i.val then
      ReductionComp.sample (BitVec (l + s))
    else if cnt = i.val then
      ReductionComp.query ()
    else
      (ReductionComp.sample (BitVec l)).bind fun seed => Comp.pure (G.eval seed)

/-- Helper: `freshPRGHybrid q i.castSucc ≈ freshPRGStepRed i ◇ G.realOracle`. -/
private theorem freshPRG_step_real_obsEq {l s : Nat} (G : PRG l s) (q : Nat) (i : Fin q) :
    ObsEq (freshPRGHybrid G q i.castSucc)
      ((freshPRGStepRed (Op := Op) G q i).apply evalOp G.realOracle) := by
  let eager : OracleImpl (PRGSpec l s) :=
    { stateType := Nat × Option (BitVec l)
      initialState := (Dist.uniformBitVec l).map (fun seed => (0, some seed))
      queries _ st :=
        if st.1 < i.val then
          (Dist.uniformBitVec (l + s)).map (fun y => (y, (st.1 + 1, st.2)))
        else if st.1 = i.val then
          match st.2 with
          | some seed => Dist.pure (G.eval seed, (st.1 + 1, none))
          | none => (Dist.uniformBitVec l).map (fun seed => (G.eval seed, (st.1 + 1, none)))
        else
          (Dist.uniformBitVec l).map (fun seed => (G.eval seed, (st.1 + 1, none))) }
  have h1 : ObsEq (freshPRGHybrid G q i.castSucc) eager := by
    obs_eq_by_rand_abstraction (fun cnt : Nat =>
      if cnt ≤ i.val then (Dist.uniformBitVec l).map (fun seed => (cnt, some seed))
      else Dist.pure (cnt, none))
    refine ⟨?_, ?_⟩
    · simp only [freshPRGHybrid, eager, Nat.zero_le, ↓reduceIte, Dist.pure_bind]
    · intro _ (cnt : Nat)
      by_cases hlt : cnt < i.val
      · have hle1 : cnt ≤ i.val := by omega
        have hle2 : cnt + 1 ≤ i.val := by omega
        have hltC : cnt < (Fin.castSucc i).val := hlt
        simp only [freshPRGHybrid, eager, hlt, hltC, hle1, hle2, ↓reduceIte,
          Dist.bind_map, bindSecond_apply]
        exact dist_bind_map_comm (Dist.uniformBitVec (l + s)) (Dist.uniformBitVec l)
          (fun y seed => (y, (cnt + 1, some seed)))
      · by_cases heq : cnt = i.val
        · subst heq
          have hle1 : i.val ≤ i.val := Nat.le_refl _
          have hnle2 : ¬ (i.val + 1 ≤ i.val) := by omega
          have hnltC : ¬ (i.val < (Fin.castSucc i).val) := by dsimp [Fin.castSucc]; omega
          simp only [freshPRGHybrid, eager, hlt, hnltC, hle1, hnle2, ↓reduceIte,
            Dist.bind_map, bindSecond_apply]
          rfl
        · have hnle1 : ¬ (cnt ≤ i.val) := by omega
          have hnle2 : ¬ (cnt + 1 ≤ i.val) := by omega
          have hnltC : ¬ (cnt < (Fin.castSucc i).val) := by dsimp [Fin.castSucc]; omega
          simp only [freshPRGHybrid, eager, hlt, heq, hnltC, hnle1, hnle2, ↓reduceIte,
            Dist.bind_map, Dist.pure_bind, bindSecond_apply]
          rfl
  have h2 : ObsEq ((freshPRGStepRed (Op := Op) G q i).apply evalOp G.realOracle) eager := by
    obs_eq_by_abstraction (fun st : Nat × BitVec l =>
      (st.1, if st.1 ≤ i.val then some st.2 else none))
    refine ⟨?_, ?_⟩
    · simp only [OracleReduction.apply, freshPRGStepRed, PRG.realOracle, eager,
        evalAdversaryState_pure, Dist.map_bind, Dist.map_pure, Nat.zero_le, ↓reduceIte]
      rfl
    · intro _ ⟨(cnt : Nat), (seed : BitVec l)⟩
      by_cases hlt : cnt < i.val
      · have hle1 : cnt ≤ i.val := by omega
        have hle2 : cnt + 1 ≤ i.val := by omega
        simp only [OracleReduction.apply, freshPRGStepRed, PRG.realOracle, eager,
          evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_sample,
          ComputableSample.uniformDist_bitVec, hlt, hle1, ↓reduceIte,
          Dist.pure_bind, Dist.map_map]
        apply congrArg (Dist.map · (Dist.uniformBitVec (l + s)))
        funext y; dsimp only [mapSecond]; simp only [hle2, ↓reduceIte]
      · by_cases heq : cnt = i.val
        · subst heq
          have hle1 : i.val ≤ i.val := Nat.le_refl _
          have hnle2 : ¬ (i.val + 1 ≤ i.val) := by omega
          simp only [OracleReduction.apply, freshPRGStepRed, PRG.realOracle, eager,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
            hlt, hle1, hnle2, ↓reduceIte, Dist.pure_bind, Dist.map_pure, mapSecond_apply]
        · have hnle2 : ¬ (cnt + 1 ≤ i.val) := by omega
          simp only [OracleReduction.apply, freshPRGStepRed, PRG.realOracle, eager,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_sample, evalReduction_pure,
            ComputableSample.uniformDist_bitVec, hlt, heq, ↓reduceIte,
            Dist.pure_bind, Dist.bind_map, Dist.map_bind]
          apply congrArg (Dist.bind (Dist.uniformBitVec l))
          funext sd; simp only [Dist.map_pure, mapSecond_apply, hnle2, ↓reduceIte]
  intro OpI' Op' evalOp' D' hD'
  exact obsEq_trans h1 (ObsClose.symm h2) evalOp' D' hD'

/-- Helper: `freshPRGStepRed i ◇ PRG.idealOracle l s ≈ freshPRGHybrid q i.succ`. -/
private theorem freshPRG_step_ideal_obsEq {l s : Nat} (G : PRG l s) (q : Nat) (i : Fin q) :
    ObsEq ((freshPRGStepRed (Op := Op) G q i).apply evalOp (PRG.idealOracle l s))
      (freshPRGHybrid G q i.succ) := by
  let eager : OracleImpl (PRGSpec l s) :=
    { stateType := Nat × Option (BitVec (l + s))
      initialState := (Dist.uniformBitVec (l + s)).map (fun y => (0, some y))
      queries _ st :=
        if st.1 < i.val then
          (Dist.uniformBitVec (l + s)).map (fun y => (y, (st.1 + 1, st.2)))
        else if st.1 = i.val then
          match st.2 with
          | some y => Dist.pure (y, (st.1 + 1, none))
          | none => (Dist.uniformBitVec (l + s)).map (fun y => (y, (st.1 + 1, none)))
        else
          (Dist.uniformBitVec l).map (fun seed => (G.eval seed, (st.1 + 1, none))) }
  have h1 : ObsEq ((freshPRGStepRed (Op := Op) G q i).apply evalOp (PRG.idealOracle l s)) eager := by
    obs_eq_by_abstraction (fun st : Nat × BitVec (l + s) =>
      (st.1, if st.1 ≤ i.val then some st.2 else none))
    refine ⟨?_, ?_⟩
    · simp only [OracleReduction.apply, freshPRGStepRed, PRG.idealOracle, eager,
        evalAdversaryState_pure, Dist.map_bind, Dist.map_pure, Nat.zero_le, ↓reduceIte]
      rfl
    · intro _ ⟨(cnt : Nat), (y₀ : BitVec (l + s))⟩
      by_cases hlt : cnt < i.val
      · have hle1 : cnt ≤ i.val := by omega
        have hle2 : cnt + 1 ≤ i.val := by omega
        simp only [OracleReduction.apply, freshPRGStepRed, PRG.idealOracle, eager,
          evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_sample,
          ComputableSample.uniformDist_bitVec, hlt, hle1, ↓reduceIte,
          Dist.pure_bind, Dist.map_map]
        apply congrArg (Dist.map · (Dist.uniformBitVec (l + s)))
        funext y; dsimp only [mapSecond]; simp only [hle2, ↓reduceIte]
      · by_cases heq : cnt = i.val
        · subst heq
          have hle1 : i.val ≤ i.val := Nat.le_refl _
          have hnle2 : ¬ (i.val + 1 ≤ i.val) := by omega
          simp only [OracleReduction.apply, freshPRGStepRed, PRG.idealOracle, eager,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
            hlt, hle1, hnle2, ↓reduceIte, Dist.pure_bind, Dist.map_pure, mapSecond_apply]
        · have hnle2 : ¬ (cnt + 1 ≤ i.val) := by omega
          simp only [OracleReduction.apply, freshPRGStepRed, PRG.idealOracle, eager,
            evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_sample, evalReduction_pure,
            ComputableSample.uniformDist_bitVec, hlt, heq, ↓reduceIte,
            Dist.pure_bind, Dist.bind_map, Dist.map_bind]
          apply congrArg (Dist.bind (Dist.uniformBitVec l))
          funext sd; simp only [Dist.map_pure, mapSecond_apply, hnle2, ↓reduceIte]
  have h2 : ObsEq (freshPRGHybrid G q i.succ) eager := by
    obs_eq_by_rand_abstraction (fun cnt : Nat =>
      if cnt ≤ i.val then (Dist.uniformBitVec (l + s)).map (fun y => (cnt, some y))
      else Dist.pure (cnt, none))
    refine ⟨?_, ?_⟩
    · simp only [freshPRGHybrid, eager, Nat.zero_le, ↓reduceIte, Dist.pure_bind]
    · intro _ (cnt : Nat)
      by_cases hlt : cnt < i.val
      · have hle1 : cnt ≤ i.val := by omega
        have hle2 : cnt + 1 ≤ i.val := by omega
        have hltS : cnt < (Fin.succ i).val := by dsimp [Fin.succ]; omega
        simp only [freshPRGHybrid, eager, hlt, hltS, hle1, hle2, ↓reduceIte,
          Dist.bind_map, bindSecond_apply]
        exact dist_bind_map_comm (Dist.uniformBitVec (l + s)) (Dist.uniformBitVec (l + s))
          (fun y₁ y₂ => (y₁, (cnt + 1, some y₂)))
      · by_cases heq : cnt = i.val
        · subst heq
          have hle1 : i.val ≤ i.val := Nat.le_refl _
          have hnle2 : ¬ (i.val + 1 ≤ i.val) := by omega
          have hltS : i.val < (Fin.succ i).val := by dsimp [Fin.succ]; omega
          simp only [freshPRGHybrid, eager, hlt, hltS, hle1, hnle2, ↓reduceIte,
            Dist.bind_map, bindSecond_apply]
          rfl
        · have hnle1 : ¬ (cnt ≤ i.val) := by omega
          have hnle2 : ¬ (cnt + 1 ≤ i.val) := by omega
          have hnltS : ¬ (cnt < (Fin.succ i).val) := by dsimp [Fin.succ]; omega
          simp only [freshPRGHybrid, eager, hlt, heq, hnltS, hnle1, hnle2, ↓reduceIte,
            Dist.bind_map, Dist.pure_bind, bindSecond_apply]
          rfl
  intro OpI' Op' evalOp' D' hD'
  exact obsEq_trans h1 (ObsClose.symm h2) evalOp' D' hD'

/-- **Multi-Sample PRG from Single-Sample PRG** for `q`-query adversaries (weight `q`). -/
def freshPRG_of_securePRG_proof {l s : Nat} (G : PRG l s) (q : Nat) :
    IndProof evalOp (SecurePRGAssumptions G) WinAssumptions.empty (.ofNat q)
      G.freshRealOracle (PRG.freshIdealOracle l s) := by
  refine IndProof.longStep q (freshPRGHybrid G q) _ _ ?_ ?_ ?_
  · -- `freshRealOracle ≈ freshPRGHybrid q 0`
    by_abstraction ← (fun _ : Nat => ())
    refine ⟨rfl, fun _ _ => ?_⟩
    simp [PRG.freshRealOracle, OracleImpl.stateless, freshPRGHybrid, Dist.map_map]
  · -- `freshPRGHybrid q (Fin.last q) ≈ freshIdealOracle` (for `≤ q` queries)
    refine IndProof.ofObsEqBounded (ObsClose.symm ?_)
    apply obsEqBounded_of_correctAbstractionBounded _ _ (fun k (_ : Unit) => q - k) q
    refine ⟨by simp [PRG.freshIdealOracle, OracleImpl.stateless, freshPRGHybrid], ?_⟩
    intro _ k hk _
    left
    have hlt : q - (k + 1) < (Fin.last q).val := by simp [Fin.last]; omega
    have hsub : q - (k + 1) + 1 = q - k := by omega
    simp only [PRG.freshIdealOracle, OracleImpl.stateless, freshPRGHybrid, hlt, hsub, ↓reduceIte, Dist.map_map]
    rfl
  · -- Step `i : Fin q`
    intro i
    game_hopping [
      freshPRGHybrid G q i.castSucc,
      (freshPRGStepRed (Op := Op) G q i).apply evalOp G.realOracle,
      (freshPRGStepRed (Op := Op) G q i).apply evalOp (PRG.idealOracle l s),
      freshPRGHybrid G q i.succ
    ]
    · exact IndProof.ofObsEq (freshPRG_step_real_obsEq G q i)
    · exact IndProof.ofObsEq (freshPRG_step_ideal_obsEq G q i)

/-! ### Part 2: Non-Constant-Depth GGM PRF from Multi-Sample PRG (`κ`-Step Hybrid) -/

/-- Functional level-`k` GGM hybrid oracle (`k : Fin (κ + 1)`):
maintains a map `List Bool → Option (BitVec l)` lazily caching uniform `BitVec l` seeds at
level-`k` prefixes `(bitsOf κ x).take k`, then expanding the remaining `κ - k` bits with `ggmWalk G`. -/
def ggmFnHybrid {l : Nat} (G : PRG l l) (κ : Nat) (k : Fin (κ + 1)) :
    OracleImpl (PRFSpec (BitVec κ) (BitVec l)) where
  stateType := List Bool → Option (BitVec l)
  initialState := Dist.pure (fun _ => none)
  queries x tbl :=
    let bs := bitsOf κ x
    let pref := bs.take k.val
    let suf := bs.drop k.val
    match tbl pref with
    | some s => Dist.pure (ggmWalk G s suf, tbl)
    | none =>
      (Dist.uniformBitVec l).map (fun s =>
        (ggmWalk G s suf, fun q => if q = pref then some s else tbl q))

/-- Explicit computable reduction for GGM level `i : Fin κ`:
caches level-`i` prefixes to `(s₀, s₁) : BitVec l × BitVec l` obtained by splitting a fresh
query to the inner multi-sample PRG oracle `PRGSpec l l`! -/
def ggmStepRed {l : Nat} (G : PRG l l) (κ : Nat) (i : Fin κ) :
    OracleReduction Op (PRGSpec l l) (PRFSpec (BitVec κ) (BitVec l)) where
  stateType := RFTable (List Bool) (BitVec l × BitVec l)
  initialState := Comp.pure []
  queries x :=
    let bs := bitsOf κ x
    let pref := bs.take i.val
    let b := bs.getD i.val false
    let suf := bs.drop (i.val + 1)
    ReductionComp.get.bind fun tbl =>
    match tbl.lookup pref with
    | some (s₀, s₁) => Comp.pure (ggmWalk G (if b then s₁ else s₀) suf)
    | none =>
      (ReductionComp.query ()).bind fun y =>
      let pair := bitVecSplit y
      (ReductionComp.set ((pref, pair) :: tbl)).bind fun _ =>
      Comp.pure (ggmWalk G (if b then pair.2 else pair.1) suf)

/-- Query bound of `ggmStepRed`: each outer query makes at most `1` inner PRG query, so
`q` outer queries make at most `q` inner queries! -/
theorem ggmStepRed_queryBound {l : Nat} (G : PRG l l) (κ : Nat) (i : Fin κ) (q : Nat) :
    (ggmStepRed (Op := Op) G κ i).QueryBound (.ofNat q) (.ofNat q) := by
  have hlin : (ggmStepRed (Op := Op) G κ i).QueryBound (.ofNat q) (.ofNat (0 + q * 1)) :=
    OracleReduction.QueryBound.linear (ggmStepRed (Op := Op) G κ i) 0 1
    (Comp.QueryLe.pure _) (fun x => by
      dsimp only [ggmStepRed]
      change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
      refine Comp.QueryLe.bind ?_ (fun tbl => ?_)
      · exact Comp.QueryLe.callFree ReductionEffect.getState _ rfl (fun _ => Comp.QueryLe.pure _)
      · cases tbl.lookup ((bitsOf κ x).take i.val) with
        | some p => exact Comp.QueryLe.mono (Comp.QueryLe.pure _) (ENat.ofNat_le_ofNat.mpr (Nat.zero_le 1))
        | none =>
          change Comp.QueryLe ReductionEffect.isOracle (1 + 0) _
          refine Comp.QueryLe.bind ?_ (fun y => ?_)
          · change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
            exact Comp.QueryLe.callCount (count := ReductionEffect.isOracle) (ReductionEffect.oracle ()) _ rfl (fun _ => Comp.QueryLe.pure _)
          · change Comp.QueryLe ReductionEffect.isOracle (0 + 0) _
            refine Comp.QueryLe.bind ?_ (fun _ => Comp.QueryLe.pure _)
            exact Comp.QueryLe.callFree (ReductionEffect.setState _) _ rfl (fun _ => Comp.QueryLe.pure _)) q
  have hq : 0 + q * 1 = q := by omega
  rw [hq] at hlin
  intro Out A hA
  exact hlin A hA

/-- Helper: mapping values of an `RFTable` preserves `lookup`. -/
theorem rfTable_lookup_map {K V₁ V₂ : Type} [DecidableEq K] (f : V₁ → V₂)
    (tbl : RFTable K V₁) (k : K) :
    RFTable.lookup (tbl.map fun p => (p.1, f p.2)) k = (tbl.lookup k).map f := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.map_cons, RFTable.lookup]
    by_cases h : k = k'
    · simp [h]
    · simp [h, ih]

/-- Helper: mapping keys of an `RFTable` along an injective function `g` preserves `lookup`. -/
theorem rfTable_lookup_mapKey {K₁ K₂ V : Type} [DecidableEq K₁] [DecidableEq K₂]
    (g : K₁ → K₂) (hg : ∀ x y, g x = g y → x = y) (tbl : RFTable K₁ V) (k : K₁) :
    RFTable.lookup (tbl.map fun p => (g p.1, p.2)) (g k) = tbl.lookup k := by
  induction tbl with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k', v⟩
    simp only [List.map_cons, RFTable.lookup]
    by_cases h : k = k'
    · subst h; simp
    · have hne : g k ≠ g k' := fun heq => h (hg k k' heq)
      simp [h, hne, ih]

/-! ### Sibling-Completion Abstraction for `ggmStepRed ◇ freshIdealOracle ≈ ggmFnHybrid (i + 1)` -/

/-- Association table mapping level-`i` prefixes to optional left/right sibling seeds. -/
abbrev OptPairTable (l : Nat) := List (List Bool × (Option (BitVec l) × Option (BitVec l)))

/-- Lookup in `OptPairTable`. -/
def OptPairTable.lookup {l : Nat} : OptPairTable l → List Bool → Option (Option (BitVec l) × Option (BitVec l))
  | [], _ => none
  | (k, v) :: rest, q => if q = k then some v else OptPairTable.lookup rest q

/-- Update slot `b` for key `q` in `OptPairTable` (in-place if present, appending if absent). -/
def OptPairTable.setBit {l : Nat} : OptPairTable l → List Bool → Bool → BitVec l → OptPairTable l
  | [], q, b, s => [(q, if b then (none, some s) else (some s, none))]
  | (k, (o₀, o₁)) :: rest, q, b, s =>
    if q = k then (k, if b then (o₀, some s) else (some s, o₁)) :: rest
    else (k, (o₀, o₁)) :: OptPairTable.setBit rest q b s

theorem optPairTable_map_fst_setBit {l : Nat} (tbl : OptPairTable l) (q : List Bool) (b : Bool) (s : BitVec l) :
    (tbl.setBit q b s).map Prod.fst =
      if q ∈ tbl.map Prod.fst then tbl.map Prod.fst else tbl.map Prod.fst ++ [q] := by
  induction tbl with
  | nil => simp [OptPairTable.setBit]
  | cons hd tl ih =>
    rcases hd with ⟨k, o₀, o₁⟩
    simp only [OptPairTable.setBit, List.map_cons, List.mem_cons]
    by_cases hqk : q = k
    · subst hqk; simp
    · simp only [hqk, ↓reduceIte, false_or, List.map_cons, ih]
      split <;> simp

theorem optPairTable_nodup_setBit {l : Nat} (tbl : OptPairTable l) (hnd : (tbl.map Prod.fst).Nodup)
    (q : List Bool) (b : Bool) (s : BitVec l) :
    ((tbl.setBit q b s).map Prod.fst).Nodup := by
  rw [optPairTable_map_fst_setBit]
  split
  · exact hnd
  · next hnot =>
    refine List.nodup_append.mpr ⟨hnd, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
    intro x hx y hy hEq
    subst hEq
    simp only [List.mem_singleton] at hy
    subst hy
    exact hnot hx

/-- Fill an `Option (BitVec l)` with `Dist.uniformBitVec l` when `none`. -/
def fillOpt {l : Nat} : Option (BitVec l) → Dist (BitVec l)
  | some s => Dist.pure s
  | none   => Dist.uniformBitVec l

/-- Fill an optional sibling pair into a pair of `BitVec l`. -/
def fillPair {l : Nat} (p : Option (BitVec l) × Option (BitVec l)) : Dist (BitVec l × BitVec l) :=
  (fillOpt p.1).bind fun a => (fillOpt p.2).map fun b => (a, b)

/-- Independently complete every missing sibling in an `OptPairTable l`. -/
def fillTable {l : Nat} : OptPairTable l → Dist (RFTable (List Bool) (BitVec l × BitVec l))
  | [] => Dist.pure []
  | (k, p) :: rest =>
    (fillPair p).bind fun ab => (fillTable rest).map fun rest' => (k, ab) :: rest'

/-- Flatten an `OptPairTable l` into a level-`(i + 1)` lookup function `List Bool → Option (BitVec l)`. -/
def optPairToFn {l : Nat} (tbl : OptPairTable l) (q : List Bool) : Option (BitVec l) :=
  match q.reverse with
  | b :: revPref =>
    match tbl.lookup revPref.reverse with
    | some (o₀, o₁) => if b then o₁ else o₀
    | none => none
  | [] => none

theorem optPairToFn_append_singleton {l : Nat} (tbl : OptPairTable l) (pref : List Bool) (b : Bool) :
    optPairToFn tbl (pref ++ [b]) =
    match tbl.lookup pref with
    | some (o₀, o₁) => if b then o₁ else o₀
    | none => none := by
  unfold optPairToFn
  simp [List.reverse_append, List.reverse_reverse]

theorem optPairTable_lookup_setBit {l : Nat} (tbl : OptPairTable l) (hnd : (tbl.map Prod.fst).Nodup)
    (pref q : List Bool) (b : Bool) (s : BitVec l) :
    (tbl.setBit pref b s).lookup q =
    if q = pref then
      match tbl.lookup pref with
      | some (o₀, o₁) => some (if b then (o₀, some s) else (some s, o₁))
      | none => some (if b then (none, some s) else (some s, none))
    else tbl.lookup q := by
  induction tbl with
  | nil =>
    simp only [OptPairTable.setBit, OptPairTable.lookup]
  | cons hd tl ih =>
    rcases hd with ⟨k, o₀, o₁⟩
    have hcons : k ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := List.nodup_cons.mp hnd
    simp only [OptPairTable.setBit, OptPairTable.lookup]
    by_cases hpk : pref = k
    · subst hpk
      simp only [↓reduceIte, OptPairTable.lookup]
      by_cases hqp : q = pref <;> simp [hqp]
    · simp only [hpk, ↓reduceIte, OptPairTable.lookup]
      by_cases hqk : q = k
      · subst hqk
        have hne : q ≠ pref := fun h => hpk h.symm
        simp [hne]
      · simp only [hqk, ↓reduceIte]
        exact ih hcons.2

/-- Updating `tbl` with `setBit pref b s` updates `optPairToFn` at `pref ++ [b]` to `some s`
(when slot `b` was `none`) and leaves all other keys unchanged! -/
theorem optPairToFn_setBit {l : Nat} (tbl : OptPairTable l) (hnd : (tbl.map Prod.fst).Nodup)
    (pref : List Bool) (b : Bool) (s : BitVec l) :
    optPairToFn (tbl.setBit pref b s) =
    fun q => if q = pref ++ [b] then some s else optPairToFn tbl q := by
  funext q
  unfold optPairToFn
  cases hrev : q.reverse with
  | nil =>
    have hqnil : q = [] := List.reverse_eq_nil_iff.mp hrev
    subst hqnil
    have hne : ([] : List Bool) ≠ pref ++ [b] := by simp
    simp [hne]
  | cons b' revPref =>
    have hqeq : q = revPref.reverse ++ [b'] := by
      have h1 := congrArg List.reverse hrev
      simpa [List.reverse_reverse] using h1
    dsimp only
    rw [optPairTable_lookup_setBit tbl hnd pref revPref.reverse b s]
    by_cases hpeq : revPref.reverse = pref
    · subst hpeq
      by_cases hbeq : b' = b
      · subst hbeq
        simp only [hqeq, ↓reduceIte]
        cases tbl.lookup revPref.reverse with
        | none => cases b' <;> simp
        | some p => cases b' <;> simp
      · have hne : q ≠ revPref.reverse ++ [b] := by
          rw [hqeq]; intro h
          have := List.append_cancel_left h
          injection this with h1
          exact hbeq h1
        simp only [hne, ↓reduceIte]
        cases tbl.lookup revPref.reverse with
        | none => cases b <;> cases b' <;> simp_all
        | some p => cases b <;> cases b' <;> simp_all
    · have hne : q ≠ pref ++ [b] := by
        rw [hqeq]; intro h
        have h1 := List.append_inj_left' h rfl
        exact hpeq h1
      simp [hpeq, hne]

/-- Key lemma 1 for `fillTable`: if `tbl.lookup pref = none`, every `t'` in `fillTable tbl`
has `t'.lookup pref = none`! -/
theorem fillTable_lookup_none {l : Nat} (tbl : OptPairTable l) (pref : List Bool)
    (hnone : tbl.lookup pref = none) {α : Type}
    (cont : Option (BitVec l × BitVec l) → RFTable (List Bool) (BitVec l × BitVec l) → Dist α) :
    (fillTable tbl).bind (fun t' => cont (RFTable.lookup t' pref) t') =
    (fillTable tbl).bind (fun t' => cont none t') := by
  induction tbl generalizing cont with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, p⟩
    simp only [OptPairTable.lookup] at hnone
    have hne : pref ≠ k := by intro h; rw [h] at hnone; simp at hnone
    simp only [hne, ↓reduceIte] at hnone
    simp only [fillTable, Dist.bind_assoc, Dist.bind_map]
    apply congrArg (Dist.bind (fillPair p))
    funext ab
    have hstep := ih hnone (fun opt rest' => cont opt ((k, ab) :: rest'))
    have hrew : (fun rest' : RFTable (List Bool) (BitVec l × BitVec l) =>
          cont (RFTable.lookup ((k, ab) :: rest') pref) ((k, ab) :: rest')) =
        (fun rest' => cont (RFTable.lookup rest' pref) ((k, ab) :: rest')) := by
      funext rest'; simp [RFTable.lookup, hne]
    rw [hrew, hstep]

/-- Key lemma 2 for `fillTable`: if `tbl.lookup pref = some (o₀, o₁)`, reading slot `b` from the
filled table equals sampling `fillOpt (if b then o₁ else o₀)` and updating `tbl` via `setBit`! -/
theorem fillTable_lookup_some {l : Nat} (tbl : OptPairTable l) (hnd : (tbl.map Prod.fst).Nodup)
    (pref : List Bool) (o₀ o₁ : Option (BitVec l)) (hsome : tbl.lookup pref = some (o₀, o₁))
    (b : Bool) {α : Type}
    (cont : BitVec l → RFTable (List Bool) (BitVec l × BitVec l) → Dist α) :
    (fillTable tbl).bind (fun t' =>
      match RFTable.lookup t' pref with
      | some (s₀, s₁) => cont (if b then s₁ else s₀) t'
      | none => cont 0 t') =
    (fillOpt (if b then o₁ else o₀)).bind (fun s =>
      (fillTable (tbl.setBit pref b s)).bind (fun t' => cont s t')) := by
  induction tbl generalizing cont with
  | nil => simp [OptPairTable.lookup] at hsome
  | cons hd tl ih =>
    rcases hd with ⟨k, p₀, p₁⟩
    have hcons : k ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := List.nodup_cons.mp hnd
    simp only [OptPairTable.lookup] at hsome
    by_cases hpk : pref = k
    · subst hpk
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
      rcases hsome with ⟨rfl, rfl⟩
      simp only [fillTable, OptPairTable.setBit, ↓reduceIte, Dist.bind_assoc, Dist.bind_map]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, fillPair, Dist.bind_assoc, Dist.bind_map]
        apply congrArg (Dist.bind (fillOpt p₀))
        funext s₀
        simp only [fillOpt, Dist.pure_bind]
        apply congrArg (Dist.bind (fillOpt p₁))
        funext s₁
        apply congrArg (Dist.bind (fillTable tl))
        funext rest'
        simp [RFTable.lookup]
      | true =>
        simp only [↓reduceIte, fillPair, Dist.bind_assoc, Dist.bind_map]
        rw [Dist.bind_comm (fillOpt p₀) (fillOpt p₁)]
        apply congrArg (Dist.bind (fillOpt p₁))
        funext s₁
        apply congrArg (Dist.bind (fillOpt p₀))
        funext s₀
        simp only [fillOpt, Dist.pure_bind]
        apply congrArg (Dist.bind (fillTable tl))
        funext rest'
        simp [RFTable.lookup]
    · simp only [hpk, ↓reduceIte] at hsome
      simp only [fillTable, OptPairTable.setBit, hpk, ↓reduceIte, Dist.bind_assoc, Dist.bind_map]
      rw [Dist.bind_comm (fillOpt (if b then o₁ else o₀)) (fillPair (p₀, p₁))]
      apply congrArg (Dist.bind (fillPair (p₀, p₁)))
      funext ab
      have hstep := ih hcons.2 hsome (fun s rest' => cont s ((k, ab) :: rest'))
      have hrew : (fun rest' : RFTable (List Bool) (BitVec l × BitVec l) =>
            match RFTable.lookup ((k, ab) :: rest') pref with
            | some (s₀, s₁) => cont (if b then s₁ else s₀) ((k, ab) :: rest')
            | none => cont 0 ((k, ab) :: rest')) =
          (fun rest' =>
            match RFTable.lookup rest' pref with
            | some (s₀, s₁) => cont (if b then s₁ else s₀) ((k, ab) :: rest')
            | none => cont 0 ((k, ab) :: rest')) := by
        funext rest'; simp [RFTable.lookup, hpk]
      rw [hrew, hstep]

/-- Key lemma 3 for `fillTable`: appending a new key `(pref, ...)` via `setBit` when `pref ∉ tbl`
matches sampling both siblings `(s₀, s₁)` uniformly and extending the lookup function at `pref`! -/
theorem fillTable_setBit_none {l : Nat} (tbl : OptPairTable l) (pref : List Bool)
    (hnone : tbl.lookup pref = none) (b : Bool) {α : Type}
    (cont : BitVec l → (List Bool → Option (BitVec l × BitVec l)) → Dist α) :
    (Dist.uniformBitVec l).bind (fun s =>
      (fillTable (tbl.setBit pref b s)).bind (fun t' => cont s (RFTable.lookup t'))) =
    (fillTable tbl).bind (fun t' =>
      (Dist.uniformBitVec l).bind fun s₀ =>
      (Dist.uniformBitVec l).bind fun s₁ =>
        cont (if b then s₁ else s₀) (fun q => if q = pref then some (s₀, s₁) else RFTable.lookup t' q)) := by
  induction tbl generalizing cont with
  | nil =>
    simp only [OptPairTable.setBit, fillTable, fillPair, Dist.pure_bind, Dist.bind_assoc,
      Dist.bind_map]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, fillOpt, Dist.pure_bind]
      apply congrArg (Dist.bind (Dist.uniformBitVec l)); funext s₀
      apply congrArg (Dist.bind (Dist.uniformBitVec l)); funext s₁
      rfl
    | true =>
      simp only [↓reduceIte, fillOpt, Dist.pure_bind]
      rw [Dist.bind_comm (Dist.uniformBitVec l) (Dist.uniformBitVec l)]
      apply congrArg (Dist.bind (Dist.uniformBitVec l)); funext s₀
      apply congrArg (Dist.bind (Dist.uniformBitVec l)); funext s₁
      rfl
  | cons hd tl ih =>
    rcases hd with ⟨k, p⟩
    simp only [OptPairTable.lookup] at hnone
    have hne : pref ≠ k := by intro h; rw [h] at hnone; simp at hnone
    simp only [hne, ↓reduceIte] at hnone
    simp only [OptPairTable.setBit, hne, ↓reduceIte, fillTable, Dist.bind_assoc, Dist.bind_map]
    rw [Dist.bind_comm (Dist.uniformBitVec l) (fillPair p)]
    apply congrArg (Dist.bind (fillPair p))
    funext ab
    have hstep := ih hnone (fun s f => cont s (fun q => if q = k then some ab else f q))
    have hL2 : (fun s => (fillTable (OptPairTable.setBit tl pref b s)).bind fun rest' => cont s (RFTable.lookup ((k, ab) :: rest'))) =
        (fun s => (fillTable (OptPairTable.setBit tl pref b s)).bind fun rest' => cont s (fun q => if q = k then some ab else RFTable.lookup rest' q)) := by
      funext s; apply congrArg (Dist.bind _); funext rest'; congr 1
    rw [hL2, hstep]
    apply congrArg (Dist.bind (fillTable tl)); funext rest'
    apply congrArg (Dist.bind (Dist.uniformBitVec l)); funext s₀
    apply congrArg (Dist.bind (Dist.uniformBitVec l)); funext s₁
    congr 1
    funext q
    simp only [RFTable.lookup]
    by_cases hqk : q = k
    · subst hqk; simp [hne.symm]
    · simp [hqk]

/-- Intermediate functional pair oracle at level `i`: maps level-`i` prefixes to `(s₀, s₁)`. -/
private def ggmPairFnOracle {l : Nat} (G : PRG l l) (κ : Nat) (i : Fin κ) :
    OracleImpl (PRFSpec (BitVec κ) (BitVec l)) where
  stateType := List Bool → Option (BitVec l × BitVec l)
  initialState := Dist.pure (fun _ => none)
  queries x tbl :=
    let bs := bitsOf κ x
    let pref := bs.take i.val
    let b := bs.getD i.val false
    let suf := bs.drop (i.val + 1)
    match tbl pref with
    | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, tbl)
    | none =>
      (Dist.uniformBitVec l).bind fun s₀ =>
      (Dist.uniformBitVec l).map fun s₁ =>
        (ggmWalk G (if b then s₁ else s₀) suf,
         fun q => if q = pref then some (s₀, s₁) else tbl q)

/-- Intermediate deduplicated `OptPairTable` oracle at level `i`. -/
private def ggmOptPairOracle {l : Nat} (G : PRG l l) (κ : Nat) (i : Fin κ) :
    OracleImpl (PRFSpec (BitVec κ) (BitVec l)) where
  stateType := { tbl : OptPairTable l // (tbl.map Prod.fst).Nodup }
  initialState := Dist.pure ⟨[], List.nodup_nil⟩
  queries x st :=
    let bs := bitsOf κ x
    let pref := bs.take i.val
    let b := bs.getD i.val false
    let suf := bs.drop (i.val + 1)
    let curOpt := match st.1.lookup pref with
      | some (o₀, o₁) => if b then o₁ else o₀
      | none => none
    match curOpt with
    | some s => Dist.pure (ggmWalk G s suf, st)
    | none =>
      (Dist.uniformBitVec l).map (fun s =>
        (ggmWalk G s suf, ⟨st.1.setBit pref b s, optPairTable_nodup_setBit st.1 st.2 pref b s⟩))

/-- Helper: `ggmStepRed G κ i ◇ G.freshRealOracle ≈ ggmFnHybrid G κ i.castSucc`. -/
private theorem ggm_step_real_obsEq {l : Nat} (G : PRG l l) (κ : Nat) (i : Fin κ) :
    ObsEq (ggmFnHybrid G κ i.castSucc)
      ((ggmStepRed (Op := Op) G κ i).apply evalOp G.freshRealOracle) := by
  -- Map `RFTable (List Bool) (BitVec l × BitVec l) × Unit` to `List Bool → Option (BitVec l × BitVec l)`
  -- and map `ggmFnHybrid` via `tbl ↦ fun p => (tbl p).map (fun s => bitVecSplit (G.eval s))`!
  let mid : OracleImpl (PRFSpec (BitVec κ) (BitVec l)) :=
    { stateType := List Bool → Option (BitVec l × BitVec l)
      initialState := Dist.pure (fun _ => none)
      queries x tbl :=
        let bs := bitsOf κ x
        let pref := bs.take i.val
        let b := bs.getD i.val false
        let suf := bs.drop (i.val + 1)
        match tbl pref with
        | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, tbl)
        | none =>
          (Dist.uniformBitVec l).map fun s =>
            let pair := bitVecSplit (G.eval s)
            (ggmWalk G (if b then pair.2 else pair.1) suf,
             fun q => if q = pref then some pair else tbl q) }
  have h1 : ObsEq (ggmFnHybrid G κ i.castSucc) mid := by
    obs_eq_by_abstraction (fun tbl : List Bool → Option (BitVec l) =>
      fun p => (tbl p).map (fun s => bitVecSplit (G.eval s)))
    refine ⟨rfl, ?_⟩
    intro x tbl
    have hi : i.val < (bitsOf κ x).length := by rw [bitsOf_length]; exact i.isLt
    have hdrop := list_drop_eq_cons_getD (bitsOf κ x) i.val hi
    simp only [ggmFnHybrid, mid, Fin.val_castSucc]
    cases hlk : tbl ((bitsOf κ x).take i.val) with
    | some s =>
      simp only [Option.map_some, Dist.map_pure]
      rw [hdrop]; rfl
    | none =>
      simp only [Option.map_none, Dist.map_map]
      apply congrArg (Dist.map · (Dist.uniformBitVec l))
      funext s
      dsimp only [mapSecond]
      rw [hdrop]
      refine Prod.ext rfl ?_
      funext q
      by_cases hq : q = (bitsOf κ x).take i.val <;> simp [hq]
  have h2 : ObsEq ((ggmStepRed (Op := Op) G κ i).apply evalOp G.freshRealOracle) mid := by
    obs_eq_by_abstraction (fun st : RFTable (List Bool) (BitVec l × BitVec l) × Unit => st.1.lookup)
    refine ⟨rfl, ?_⟩
    intro x ⟨tbl, _⟩
    simp only [OracleReduction.apply, ggmStepRed, PRG.freshRealOracle, OracleImpl.stateless, mid,
      evalReduction_bind, evalReduction_get, Dist.pure_bind]
    cases hlk : tbl.lookup ((bitsOf κ x).take i.val) with
    | some pair =>
      simp only [evalReduction_pure, Dist.map_pure, mapSecond_apply]
    | none =>
      simp only [evalReduction_bind, evalReduction_query, evalReduction_set, evalReduction_pure,
        Dist.map_bind, Dist.bind_map, Dist.pure_bind, Dist.map_map]
      apply congrArg (Dist.map · (Dist.uniformBitVec l))
      funext s
      dsimp only [mapSecond]
      refine Prod.ext rfl ?_
      funext q; rfl
  intro OpI' Op' evalOp' D' hD'
  exact obsEq_trans h1 (ObsClose.symm h2) evalOp' D' hD'

/-- Helper: `ggmStepRed G κ i ◇ PRG.freshIdealOracle l l ≈ ggmFnHybrid G κ i.succ` via
`ggmPairFnOracle` and `ggmOptPairOracle`! -/
private theorem ggm_step_ideal_obsEq {l : Nat} (G : PRG l l) (κ : Nat) (i : Fin κ) :
    ObsEq ((ggmStepRed (Op := Op) G κ i).apply evalOp (PRG.freshIdealOracle l l))
      (ggmFnHybrid G κ i.succ) := by
  -- Hop A: `ggmStepRed ◇ freshIdealOracle ≈ ggmPairFnOracle` (deterministic `st ↦ st.1.lookup`)
  have hA : ObsEq ((ggmStepRed (Op := Op) G κ i).apply evalOp (PRG.freshIdealOracle l l))
      (ggmPairFnOracle G κ i) := by
    obs_eq_by_abstraction (fun st : RFTable (List Bool) (BitVec l × BitVec l) × Unit => st.1.lookup)
    refine ⟨rfl, ?_⟩
    intro x ⟨tbl, _⟩
    simp only [OracleReduction.apply, ggmStepRed, PRG.freshIdealOracle, OracleImpl.stateless,
      ggmPairFnOracle, evalReduction_bind, evalReduction_get, Dist.pure_bind]
    cases hlk : tbl.lookup ((bitsOf κ x).take i.val) with
    | some pair =>
      simp only [evalReduction_pure, Dist.map_pure, mapSecond_apply]
    | none =>
      simp only [evalReduction_bind, evalReduction_query, evalReduction_set, evalReduction_pure,
        Dist.map_bind, Dist.bind_map, Dist.pure_bind, Dist.map_map]
      have hsplit := uniformBitVec_map_split l l
      have hfn : (Dist.uniformBitVec (l + l)).map (fun y =>
            let pair := bitVecSplit y
            (ggmWalk G (if (bitsOf κ x).getD i.val false then pair.2 else pair.1)
              ((bitsOf κ x).drop (i.val + 1)),
             RFTable.lookup (((bitsOf κ x).take i.val, pair) :: tbl))) =
          ((Dist.uniformBitVec (l + l)).map bitVecSplit).map (fun pair =>
            (ggmWalk G (if (bitsOf κ x).getD i.val false then pair.2 else pair.1)
              ((bitsOf κ x).drop (i.val + 1)),
             fun q => if q = (bitsOf κ x).take i.val then some pair else tbl.lookup q)) := by
        rw [Dist.map_map]
        apply congrArg (Dist.map · (Dist.uniformBitVec (l + l)))
        funext y; refine Prod.ext rfl ?_; funext q; rfl
      change (Dist.uniformBitVec (l + l)).map (fun y =>
            let pair := bitVecSplit y
            (ggmWalk G (if (bitsOf κ x).getD i.val false then pair.2 else pair.1)
              ((bitsOf κ x).drop (i.val + 1)),
             RFTable.lookup (((bitsOf κ x).take i.val, pair) :: tbl))) = _
      rw [hfn, hsplit, Dist.map_bind]
      apply congrArg (Dist.bind (Dist.uniformBitVec l))
      funext s₀
      rw [Dist.map_map]
  -- Hop B: `ggmOptPairOracle ≈ ggmPairFnOracle` (randomized sibling completion `fillTable`!)
  have hB : ObsEq (ggmOptPairOracle G κ i) (ggmPairFnOracle G κ i) := by
    obs_eq_by_rand_abstraction (fun st : { tbl : OptPairTable l // (tbl.map Prod.fst).Nodup } =>
      (fillTable st.1).map RFTable.lookup)
    refine ⟨rfl, ?_⟩
    intro x ⟨tbl, hnd⟩
    let bs := bitsOf κ x
    let pref := bs.take i.val
    let b := bs.getD i.val false
    let suf := bs.drop (i.val + 1)
    simp only [ggmOptPairOracle, ggmPairFnOracle]
    cases hlk : tbl.lookup pref with
    | none =>
      simp only [Dist.bind_map, bindSecond_apply]
      have hL := fillTable_setBit_none tbl pref hlk b
        (fun s f => Dist.pure (ggmWalk G s suf, f))
      have hR := fillTable_lookup_none tbl pref hlk
        (fun opt t' => match opt with
          | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, t'.lookup)
          | none => (Dist.uniformBitVec l).bind fun s₀ =>
              (Dist.uniformBitVec l).map fun s₁ =>
                (ggmWalk G (if b then s₁ else s₀) suf,
                 fun q => if q = pref then some (s₀, s₁) else t'.lookup q))
      change (Dist.uniformBitVec l).bind (fun s =>
          (fillTable (tbl.setBit pref b s)).bind fun t' => Dist.pure (ggmWalk G s suf, t'.lookup)) =
        (fillTable tbl).bind (fun t' =>
          match t'.lookup pref with
          | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, t'.lookup)
          | none => (Dist.uniformBitVec l).bind fun s₀ =>
              (Dist.uniformBitVec l).map fun s₁ =>
                (ggmWalk G (if b then s₁ else s₀) suf,
                 fun q => if q = pref then some (s₀, s₁) else t'.lookup q))
      rw [hL, hR]
      rfl
    | some p =>
      rcases p with ⟨o₀, o₁⟩
      have hsome := fillTable_lookup_some tbl hnd pref o₀ o₁ hlk b
        (fun s t' => Dist.pure (ggmWalk G s suf, t'.lookup))
      have hR_eq : (fillTable tbl).bind (fun t' =>
            match RFTable.lookup t' pref with
            | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, RFTable.lookup t')
            | none => (Dist.uniformBitVec l).bind fun s₀ =>
                (Dist.uniformBitVec l).map fun s₁ =>
                  (ggmWalk G (if b then s₁ else s₀) suf,
                   fun q => if q = pref then some (s₀, s₁) else RFTable.lookup t' q)) =
          (fillTable tbl).bind (fun t' =>
            match RFTable.lookup t' pref with
            | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, RFTable.lookup t')
            | none => Dist.pure (ggmWalk G 0 suf, RFTable.lookup t')) := by
        have hneverNone : ∀ (t : OptPairTable l) (o : Option (BitVec l) × Option (BitVec l)),
            t.lookup pref = some o →
            ∀ (f₁ f₂ : Option (BitVec l × BitVec l) → RFTable (List Bool) (BitVec l × BitVec l) → Dist (BitVec l × (List Bool → Option (BitVec l × BitVec l)))),
              (∀ pair t', f₁ (some pair) t' = f₂ (some pair) t') →
              (fillTable t).bind (fun t' => f₁ (RFTable.lookup t' pref) t') =
              (fillTable t).bind (fun t' => f₂ (RFTable.lookup t' pref) t') := by
          intro t o ho
          induction t with
          | nil => simp [OptPairTable.lookup] at ho
          | cons hd tl iht =>
            intro f₁ f₂ hfg
            rcases hd with ⟨k, v⟩
            simp only [OptPairTable.lookup] at ho
            by_cases hpk : pref = k
            · subst hpk
              simp only [fillTable, Dist.bind_assoc, Dist.bind_map]
              apply congrArg (Dist.bind (fillPair v)); funext ab
              apply congrArg (Dist.bind (fillTable tl)); funext rest'
              simp only [RFTable.lookup, ↓reduceIte]
              exact hfg ab ((pref, ab) :: rest')
            · simp only [hpk, ↓reduceIte] at ho
              simp only [fillTable, Dist.bind_assoc, Dist.bind_map]
              apply congrArg (Dist.bind (fillPair v)); funext ab
              have hstep := iht ho
                (fun opt rest' => f₁ opt ((k, ab) :: rest'))
                (fun opt rest' => f₂ opt ((k, ab) :: rest'))
                (fun pair rest' => hfg pair ((k, ab) :: rest'))
              have hL1 : (fun rest' : RFTable (List Bool) (BitVec l × BitVec l) =>
                    f₁ (RFTable.lookup ((k, ab) :: rest') pref) ((k, ab) :: rest')) =
                  (fun rest' => f₁ (RFTable.lookup rest' pref) ((k, ab) :: rest')) := by
                funext rest'; simp [RFTable.lookup, hpk]
              have hR1 : (fun rest' : RFTable (List Bool) (BitVec l × BitVec l) =>
                    f₂ (RFTable.lookup ((k, ab) :: rest') pref) ((k, ab) :: rest')) =
                  (fun rest' => f₂ (RFTable.lookup rest' pref) ((k, ab) :: rest')) := by
                funext rest'; simp [RFTable.lookup, hpk]
              rw [hL1, hR1, hstep]
        exact hneverNone tbl (o₀, o₁) hlk
          (fun opt t' => match opt with
            | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, RFTable.lookup t')
            | none => (Dist.uniformBitVec l).bind fun s₀ =>
                (Dist.uniformBitVec l).map fun s₁ =>
                  (ggmWalk G (if b then s₁ else s₀) suf,
                   fun q => if q = pref then some (s₀, s₁) else RFTable.lookup t' q))
          (fun opt t' => match opt with
            | some (s₀, s₁) => Dist.pure (ggmWalk G (if b then s₁ else s₀) suf, RFTable.lookup t')
            | none => Dist.pure (ggmWalk G 0 suf, RFTable.lookup t'))
          (fun _ _ => rfl)
      cases hslot : (if b then o₁ else o₀) with
      | some s =>
        simp only [Dist.bind_map]
        have hLHS : (match (if b then o₁ else o₀) with
              | some s => Dist.pure (ggmWalk G s suf, (⟨tbl, hnd⟩ : { t : OptPairTable l // (t.map Prod.fst).Nodup }))
              | none => (Dist.uniformBitVec l).map fun s =>
                  (ggmWalk G s suf, ⟨tbl.setBit pref b s, optPairTable_nodup_setBit tbl hnd pref b s⟩)).bind
              (bindSecond fun st => (fillTable st.1).map RFTable.lookup) =
            (fillTable tbl).bind (fun t' => Dist.pure (ggmWalk G s suf, RFTable.lookup t')) := by
          rw [hslot]; rfl
        change (match (if b then o₁ else o₀) with
              | some s => Dist.pure (ggmWalk G s suf, (⟨tbl, hnd⟩ : { t : OptPairTable l // (t.map Prod.fst).Nodup }))
              | none => (Dist.uniformBitVec l).map fun s =>
                  (ggmWalk G s suf, ⟨tbl.setBit pref b s, optPairTable_nodup_setBit tbl hnd pref b s⟩)).bind
              (bindSecond fun st => (fillTable st.1).map RFTable.lookup) = _
        rw [hLHS, hR_eq, hsome, hslot]
        simp only [fillOpt, Dist.pure_bind]
        have hsetId : tbl.setBit pref b s = tbl := by
          clear hR_eq hsome hLHS
          induction tbl with
          | nil => simp [OptPairTable.lookup] at hlk
          | cons hd tl iht =>
            rcases hd with ⟨k, p₀, p₁⟩
            have hcons : k ∉ tl.map Prod.fst ∧ (tl.map Prod.fst).Nodup := List.nodup_cons.mp hnd
            simp only [OptPairTable.lookup] at hlk
            by_cases hpk : pref = k
            · subst hpk
              simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hlk
              rcases hlk with ⟨rfl, rfl⟩
              simp only [OptPairTable.setBit, ↓reduceIte]
              cases hb : b <;> simp_all
            · simp only [hpk, ↓reduceIte] at hlk
              simp only [OptPairTable.setBit, hpk, ↓reduceIte]
              rw [iht hcons.2 hlk]
        rw [hsetId]
      | none =>
        simp only [Dist.bind_map]
        have hLHS : (match (if b then o₁ else o₀) with
              | some s => Dist.pure (ggmWalk G s suf, (⟨tbl, hnd⟩ : { t : OptPairTable l // (t.map Prod.fst).Nodup }))
              | none => (Dist.uniformBitVec l).map fun s =>
                  (ggmWalk G s suf, ⟨tbl.setBit pref b s, optPairTable_nodup_setBit tbl hnd pref b s⟩)).bind
              (bindSecond fun st => (fillTable st.1).map RFTable.lookup) =
            (Dist.uniformBitVec l).bind (fun s =>
              (fillTable (tbl.setBit pref b s)).bind fun t' => Dist.pure (ggmWalk G s suf, RFTable.lookup t')) := by
          rw [hslot]; rfl
        change (match (if b then o₁ else o₀) with
              | some s => Dist.pure (ggmWalk G s suf, (⟨tbl, hnd⟩ : { t : OptPairTable l // (t.map Prod.fst).Nodup }))
              | none => (Dist.uniformBitVec l).map fun s =>
                  (ggmWalk G s suf, ⟨tbl.setBit pref b s, optPairTable_nodup_setBit tbl hnd pref b s⟩)).bind
              (bindSecond fun st => (fillTable st.1).map RFTable.lookup) = _
        rw [hLHS, hR_eq, hsome, hslot]
        rfl
  -- Hop C: `ggmOptPairOracle ≈ ggmFnHybrid G κ i.succ` (deterministic `st ↦ optPairToFn st.1`!)
  have hC : ObsEq (ggmOptPairOracle G κ i) (ggmFnHybrid G κ i.succ) := by
    obs_eq_by_abstraction (fun st : { tbl : OptPairTable l // (tbl.map Prod.fst).Nodup } =>
      optPairToFn st.1)
    refine ⟨?_, ?_⟩
    · simp only [ggmOptPairOracle, ggmFnHybrid, Dist.map_pure]
      congr 1; funext q; unfold optPairToFn; cases q.reverse <;> rfl
    · intro x ⟨tbl, hnd⟩
      have hi : i.val < (bitsOf κ x).length := by rw [bitsOf_length]; exact i.isLt
      have htake : (bitsOf κ x).take (i.val + 1) = (bitsOf κ x).take i.val ++ [(bitsOf κ x).getD i.val false] :=
        list_take_succ_eq_append_getD (bitsOf κ x) i.val hi
      simp only [ggmOptPairOracle, ggmFnHybrid, Fin.val_succ, htake, optPairToFn_append_singleton]
      cases hslot : (match tbl.lookup ((bitsOf κ x).take i.val) with
        | some (o₀, o₁) => if (bitsOf κ x).getD i.val false then o₁ else o₀
        | none => none) with
      | some s => rfl
      | none =>
        simp only [Dist.map_map]
        apply congrArg (Dist.map · (Dist.uniformBitVec l))
        funext s
        dsimp only [mapSecond]
        rw [optPairToFn_setBit tbl hnd ((bitsOf κ x).take i.val) ((bitsOf κ x).getD i.val false) s]
  -- Chain `hA ∘ hB.symm ∘ hC`!
  intro OpI' Op' evalOp' D' hD'
  exact obsEq_trans (obsEq_trans hA (ObsClose.symm hB)) hC evalOp' D' hD'

/-- **GGM PRF from Multi-Sample PRG** (weight `κ`, valid for any query bound `q_b`!). -/
def ggm_from_freshPRG_proof {l : Nat} (G : PRG l l) (κ : Nat) (q : Nat) :
    IndProof evalOp
      (IndAssumptions.single G.freshRealOracle (PRG.freshIdealOracle l l))
      WinAssumptions.empty (.ofNat q)
      (ggmPRF G κ).realOracle (PRF.randomFunctionOracle (BitVec κ) (BitVec l)) := by
  refine IndProof.longStep κ (ggmFnHybrid G κ) _ _ ?_ ?_ ?_
  · -- Start: `(ggmPRF G κ).realOracle ≈ ggmFnHybrid G κ 0` (lazy root seed vs eager root seed!)
    by_rand_abstraction ← (fun tbl : List Bool → Option (BitVec l) =>
      match tbl [] with
      | some s => Dist.pure s
      | none => Dist.uniformBitVec l)
    refine ⟨rfl, ?_⟩
    intro x tbl
    simp only [ggmFnHybrid, PRF.realOracle, ggmPRF, Fin.val_zero, List.take_zero, List.drop_zero,
      ComputableSample.uniformDist_bitVec]
    cases hroot : tbl [] with
    | some s =>
      simp only [Dist.pure_bind]
      dsimp only [bindSecond]
      rw [hroot]; rfl
    | none =>
      simp only [Dist.bind_map, bindSecond_apply]
      apply congrArg (Dist.bind (Dist.uniformBitVec l))
      funext s
      simp only [↓reduceIte, Dist.map_pure]
  · -- End: `ggmFnHybrid G κ (Fin.last κ) ≈ PRF.randomFunctionOracle` (via injective `bitsOf κ`!)
    by_abstraction ← (fun tbl : RFTable (BitVec κ) (BitVec l) =>
      RFTable.lookup (tbl.map fun p => (bitsOf κ p.1, p.2)))
    refine ⟨rfl, ?_⟩
    intro x tbl
    have htake : (bitsOf κ x).take κ = bitsOf κ x :=
      List.take_of_length_le (by rw [bitsOf_length]; exact Nat.le_refl κ)
    have hdrop : (bitsOf κ x).drop κ = [] :=
      List.drop_of_length_le (by rw [bitsOf_length]; exact Nat.le_refl κ)
    have hlk := rfTable_lookup_mapKey (bitsOf κ) (fun _ _ h => bitsOf_injective κ h) tbl x
    simp only [PRF.randomFunctionOracle, ggmFnHybrid, Fin.val_last, htake, hdrop, hlk,
      ggmWalk, ComputableSample.uniformDist_bitVec]
    cases tbl.lookup x with
    | some s => rfl
    | none =>
      simp only [Dist.map_map]
      apply congrArg (Dist.map · (Dist.uniformBitVec l))
      funext s
      dsimp only [mapSecond]
      refine Prod.ext rfl ?_
      funext q; rfl
  · -- Level step `i : Fin κ`: `ggmFnHybrid i.castSucc ≈ ggmFnHybrid i.succ` via `ggmStepRed G κ i`!
    intro i
    refine IndProof.trans ((ggmStepRed (Op := Op) G κ i).apply evalOp G.freshRealOracle) (.ofNat q)
      (IndProof.ofObsEq (ggm_step_real_obsEq G κ i)) ?_
    refine IndProof.trans ((ggmStepRed (Op := Op) G κ i).apply evalOp (PRG.freshIdealOracle l l)) (.ofNat q)
      (IndProof.reduction (ggmStepRed (Op := Op) G κ i) (.ofNat q) (.ofNat q)
        (ggmStepRed_queryBound G κ i q) (IndProof.assumption () (.ofNat q)))
      (IndProof.ofObsEq (ggm_step_ideal_obsEq G κ i))

/-! ### Part 3: End-to-End Standalone GGM → PRG Reduction (`ggm_prg_red`, weight `κ * q`) -/

/-- Standalone 0-`Classical.choice` reduction family of weight `κ * q` from `SecurePRF (ggmPRF G κ)`
directly to `SecurePRG G`: composes every level `i : Fin κ` with every query slot `j : Fin q`! -/
def ggm_prg_family {l : Nat} (G : PRG l l) (κ q : Nat) :
    ReductionFamily Op (PRGSpec l l) (PRFSpec (BitVec κ) (BitVec l)) :=
  ReductionFamily.family κ fun i =>
    ReductionFamily.precompose (ggmStepRed G κ i)
      (ReductionFamily.family q fun j =>
        ReductionFamily.single { red := freshPRGStepRed G q j, flip := false })

/-- Weight of `ggm_prg_family G κ q` is `κ * q`. -/
theorem ggm_prg_family_weight {l : Nat} (G : PRG l l) (κ q : Nat) :
    (ggm_prg_family (Op := Op) G κ q).weight = κ * q := by
  have hq : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => 1) = n := by
    intro n; induction n with | zero => rfl | succ m ih => simp only [ReductionFamily.sumFinNat, ih]
  have hκ : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => q) = n * q := by
    intro n
    induction n with
    | zero => simp [ReductionFamily.sumFinNat]
    | succ m ih =>
      simp only [ReductionFamily.sumFinNat, ih]
      rw [Nat.add_mul, Nat.one_mul]
  unfold ggm_prg_family ReductionFamily.weight
  dsimp only [ReductionFamily.weight]
  rw [show (fun _ : Fin κ => ReductionFamily.sumFinNat q fun _ => 1) = (fun _ => q) from by funext _; exact hq q]
  exact hκ κ

/-- Standalone 0-`Classical.choice` combined PRG distinguisher for `ggmPRF G κ`:
uniformly picks tree level `i ∈ {0, ..., κ-1}` and PRG sample index `j ∈ {0, ..., q-1}`,
then runs `freshPRGStepRed G q j ∘ ggmStepRed G κ i`! -/
def ggm_prg_red {l : Nat} (G : PRG l l) (κ q : Nat) (hpos : 0 < κ * q) :
    WinReduction Op (PRGSpec l l) (PRFSpec (BitVec κ) (BitVec l)) Bool Bool :=
  (ggm_prg_family G κ q).combine (by rw [ggm_prg_family_weight]; exact hpos)

#audit_constructive ggm_prg_red

/-- **End-to-End GGM PRF Security Theorem**:
For every `q`-query PRF adversary `D` (`0 < κ * q`):
`adv(D, GGM-PRF) ≤ (κ * q) * adv(ggm_prg_red D, PRG)`! -/
theorem ggm_securePRF_security {l : Nat} (G : PRG l l) (κ q : Nat) (hpos : 0 < κ * q)
    (D : AdversaryComp Op (PRFSpec (BitVec κ) (BitVec l)) Bool) (hD : AdversaryQueryLe (.ofNat q) D) :
    unsignedAdvantage evalOp D (ggmPRF G κ).realOracle (PRF.randomFunctionOracle (BitVec κ) (BitVec l)) ≤
    ((κ * q : Nat) : Rat) *
      unsignedAdvantage evalOp ((ggm_prg_red (Op := Op) G κ q hpos).applyToAdversary D)
        G.realOracle (PRG.idealOracle l l) := by
  -- Use exact signed soundness of `ggm_from_freshPRG_proof` + `freshPRG_of_securePRG_proof`!
  have h1 := computationalSoundness_ind_exact (ggm_from_freshPRG_proof (evalOp := evalOp) G κ q)
    (fun ℓ => Empty.elim ℓ)
    (by
      dsimp only [ggm_from_freshPRG_proof, IndProof.longStep, compileInd, IndReductionBundle.append,
        IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndReductionBundle.family,
        IndProof.ofObsEq]
      have hzero : sumRat ((List.finRange κ).map fun _ => (0 : Rat) + ((0 : Rat) + (0 : Rat))) = 0 := by
        have hz : (fun _ : Fin κ => (0 : Rat) + ((0 : Rat) + (0 : Rat))) = (fun _ => 0) := by
          funext _; grind
        rw [hz, sumRat_map_const]; grind
      rw [hzero]; grind)
    D hD
  have h2 : ∀ (i : Fin κ),
      signedAdvantage evalOp ((ggmStepRed (Op := Op) G κ i).applyToAdversary D) G.freshRealOracle (PRG.freshIdealOracle l l) =
      sumRat ((List.finRange q).map fun j =>
        signedAdvantage evalOp ((freshPRGStepRed (Op := Op) G q j).applyToAdversary ((ggmStepRed (Op := Op) G κ i).applyToAdversary D))
          G.realOracle (PRG.idealOracle l l)) := by
    intro i
    have hDᵢ : AdversaryQueryLe (.ofNat q) ((ggmStepRed (Op := Op) G κ i).applyToAdversary D) :=
      ggmStepRed_queryBound G κ i q D hD
    have hex := computationalSoundness_ind_exact (freshPRG_of_securePRG_proof (evalOp := evalOp) G q)
      (fun ℓ => Empty.elim ℓ)
      (by
        dsimp only [freshPRG_of_securePRG_proof, IndProof.longStep, compileInd,
          IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
          IndReductionBundle.family, IndProof.ofObsEq, IndProof.ofObsEqBounded, IndProof.reductionTop]
        have hzero : sumRat ((List.finRange q).map fun _ => (0 : Rat) + ((0 : Rat) + (0 : Rat))) = 0 := by
          have hz : (fun _ : Fin q => (0 : Rat) + ((0 : Rat) + (0 : Rat))) = (fun _ => 0) := by
            funext _; grind
          rw [hz, sumRat_map_const]; grind
        rw [hzero]; grind)
      ((ggmStepRed (Op := Op) G κ i).applyToAdversary D) hDᵢ
    dsimp only [IndReductionBundle.indSignedSum, freshPRG_of_securePRG_proof, IndProof.longStep,
      compileInd, IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.family, SecurePRGAssumptions, IndAssumptions.single, IndProof.ofObsEq,
      IndProof.ofObsEqBounded, IndProof.reductionTop] at hex
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_family,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
      signedAdvantage_oriented_false, signedAdvantage_identity_applyToAdversary] at hex
    have hsimp : sumRat ((List.finRange q).map fun j =>
          0 + (signedAdvantage evalOp ((freshPRGStepRed (Op := Op) G q j).applyToAdversary
            ((ggmStepRed (Op := Op) G κ i).applyToAdversary D)) G.realOracle (PRG.idealOracle l l) + 0)) =
        sumRat ((List.finRange q).map fun j =>
          signedAdvantage evalOp ((freshPRGStepRed (Op := Op) G q j).applyToAdversary
            ((ggmStepRed (Op := Op) G κ i).applyToAdversary D)) G.realOracle (PRG.idealOracle l l)) := by
      apply sumRat_congr; intro j _; grind
    rw [hsimp] at hex
    grind
  -- Combine `h1` and `h2` to show exact equality with `reductionFamilyWeightedAdvantage (ggm_prg_family G κ q)`!
  have hEq : signedAdvantage evalOp D (ggmPRF G κ).realOracle (PRF.randomFunctionOracle (BitVec κ) (BitVec l)) =
      reductionFamilyWeightedAdvantage evalOp (ggm_prg_family (Op := Op) G κ q) D
        G.realOracle (PRG.idealOracle l l) := by
    dsimp only [IndReductionBundle.indSignedSum, ggm_from_freshPRG_proof, IndProof.longStep,
      compileInd, IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.family, IndAssumptions.single, IndProof.ofObsEq] at h1
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_family,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
      signedAdvantage_oriented_false, signedAdvantage_identity_applyToAdversary] at h1
    have hL : signedAdvantage evalOp D (ggmPRF G κ).realOracle (PRF.randomFunctionOracle (BitVec κ) (BitVec l)) =
        sumRat ((List.finRange κ).map fun i =>
          signedAdvantage evalOp ((ggmStepRed (Op := Op) G κ i).applyToAdversary D)
            G.freshRealOracle (PRG.freshIdealOracle l l)) := by
      have hsimp : sumRat ((List.finRange κ).map fun i =>
            0 + (signedAdvantage evalOp ((ggmStepRed (Op := Op) G κ i).applyToAdversary D)
              G.freshRealOracle (PRG.freshIdealOracle l l) + 0)) =
          sumRat ((List.finRange κ).map fun i =>
            signedAdvantage evalOp ((ggmStepRed (Op := Op) G κ i).applyToAdversary D)
              G.freshRealOracle (PRG.freshIdealOracle l l)) := by
        apply sumRat_congr; intro i _; grind
      rw [hsimp] at h1; grind
    rw [hL]
    unfold ggm_prg_family
    rw [reductionFamilyWeightedAdvantage_family]
    apply sumRat_congr; intro i _
    rw [reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_family, h2 i]
    apply sumRat_congr; intro j _
    rw [reductionFamilyWeightedAdvantage_single, signedAdvantage_oriented_false]
  unfold unsignedAdvantage
  rw [hEq]
  have hw : 0 < (ggm_prg_family (Op := Op) G κ q).weight := by
    rw [ggm_prg_family_weight]; exact hpos
  have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp (ggm_prg_family (Op := Op) G κ q) hw D
    G.realOracle (PRG.idealOracle l l)
  rw [habs, ggm_prg_family_weight]
  exact Rat.le_refl

end GGM

end ConstructiveReductions.Examples
