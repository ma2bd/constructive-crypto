import ConstructiveReductions.Semantics.HCoeff
import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Examples.Defs.PRF
import ConstructiveReductions.Examples.Defs.SymEnc

/-!
# Showcase 6: Randomized PRF-Pad `IND-CPA-Rand` via Patarin's H-Coefficients

Demonstrates `ConstructiveReductions.Semantics.HCoeff` (`obsClose_of_hCoeff`) on the textbook
randomized IV-PRF symmetric encryption scheme `Enc_k(m; r) = (r, m ⊕ F_k(r))`:

1. **Zero-memory, zero-`Classical.choice` PRF reduction (`prfPad_prf_red`)**: stateless weight-1
   reduction replacing `F_k` with a lazy random function `RF` (`PeakStateLe ... 0`).
2. **Patarin H-Coefficients statistical hop (`rfPad_hCoeff_obsClose`)**:
   - Bad transcript event `isBad τ`: any repeated nonce `r` in the transcript `τ`, occurring in the
     ideal uniform-ciphertext world with probability at most `(q(q-1)/2) / 2^n`.
   - On every good (nonce-distinct) transcript `τ`, `interpProb oReal τ = interpProb oIdeal τ`
     exactly, so **`epsRatio = 0`**!
   - `obsClose_of_hCoeff` yields `ObsClose` with tight birthday bound `(q(q-1)/2) / 2^n`!
-/

namespace ConstructiveReductions.Examples

section HCoeffPrfPad

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Randomized PRF-pad symmetric encryption scheme:
`enc k m r = (r, m ^^^ F.eval k r)`, `dec k (r, c) = some (c ^^^ F.eval k r)`. -/
def prfPadSymEnc {Key : Type} {n : Nat} (F : PRF Key (BitVec n) (BitVec n)) :
    SymEnc Key (BitVec n) (BitVec n) (BitVec n × BitVec n) where
  enc k m r := (r, m ^^^ F.eval k r)
  dec k c   := some (c.2 ^^^ F.eval k c.1)

/-- Correctness of `prfPadSymEnc`: `dec k (enc k m r) = some m`. -/
theorem prfPadSymEnc_correct {Key : Type} {n : Nat} (F : PRF Key (BitVec n) (BitVec n))
    (k : Key) (m r : BitVec n) :
    (prfPadSymEnc F).dec k ((prfPadSymEnc F).enc k m r) = some m := by
  simp [prfPadSymEnc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- Stateless, **zero-memory** oracle reduction from `IndCpaRand (prfPadSymEnc F)` to `SecurePRF F`:
on encryption query `m`, samples a fresh nonce `r ← BitVec n`, queries the inner PRF on `r`,
and returns `(r, m ^^^ y)`. -/
def prfPadRed (n : Nat) :
    OracleReduction Op (PRFSpec (BitVec n) (BitVec n)) (SymEncSpec (BitVec n) (BitVec n × BitVec n)) :=
  OracleReduction.stateless Op _ _ fun m =>
    (ReductionComp.sample (BitVec n)).bind fun r =>
    (ReductionComp.query r).bind fun y =>
    Comp.pure (r, m ^^^ y)

/-- Standalone **zero-`Classical.choice`** weight-1 PRF distinguisher for `prfPadSymEnc`. -/
def prfPad_prf_red (n : Nat) :
    WinReduction Op (PRFSpec (BitVec n) (BitVec n))
      (SymEncSpec (BitVec n) (BitVec n × BitVec n)) Bool Bool :=
  WinReduction.ofOriented { red := prfPadRed n, flip := false }

#audit_constructive prfPad_prf_red

/-- `prfPadRed n` is strictly memory-tight with peak state footprint `0` words (`Unit` state)! -/
def prfPadRed_peakStateLe (n : Nat) :
    (prfPadRed (Op := Op) n).PeakStateLe (StateFootprint.words (S := Unit)) 0 where
  Inv _         := True
  inv_mem _ _   := Nat.le_refl 0
  init_inv      := AdversaryOutputPred.pure trivial
  step_safe _ _ _ :=
    ReductionStateSafe.rand _ _ (fun _ =>
      ReductionStateSafe.oracle _ _ (fun _ =>
        ReductionStateSafe.pure _ trivial))

/-- Query bound: `prfPadRed n` makes 1 inner PRF query per outer encryption query. -/
private theorem prfPadRed_queryBound (n q : Nat) :
    (prfPadRed (Op := Op) n).QueryBound (.ofNat q) (.ofNat q) := by
  intro Out A hA
  have hq := OracleReduction.QueryBound.linear (prfPadRed (Op := Op) n) 0 1
    (Comp.QueryLe.pure ())
    (fun m => by
      dsimp only [prfPadRed, OracleReduction.stateless, ReductionComp.sample, ReductionComp.query]
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1)
        (Comp.QueryLe.callFree (ReductionEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _))
        (fun r => ?_)
      change Comp.QueryLe ReductionEffect.isOracle ((0 + 1) + 0) _
      refine Comp.QueryLe.bind (q₁ := 0 + 1) (q₂ := 0) ?_ (fun _ => Comp.QueryLe.pure _)
      exact Comp.QueryLe.callCount (count := ReductionEffect.isOracle)
        (ReductionEffect.oracle r) Comp.pure rfl (fun _ => Comp.QueryLe.pure _))
    q A hA
  have hsimp : ENat.ofNat (0 + q * 1) = ENat.ofNat q := by congr 1; omega
  rw [hsimp] at hq
  exact hq

/-- Intermediate oracle: `prfPadSymEnc` with `F_k` replaced by a lazy random function `RF`. -/
def rfPadOracle (n : Nat) : OracleImpl (SymEncSpec (BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n)
  initialState := Dist.pure []
  queries m tbl :=
    (Dist.uniformBitVec n).bind fun r =>
      match RFTable.lookup tbl r with
      | some y => Dist.pure ((r, m ^^^ y), tbl)
      | none   => (Dist.uniformBitVec n).map fun y => ((r, m ^^^ y), (r, y) :: tbl)

/-- Hop 1: `(prfPadSymEnc F).realOracle ≈ prfPadRed n ◇ F.realOracle`. -/
private theorem prfPad_real_obsEq {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ObsEq (prfPadSymEnc F).realOracle
      ((prfPadRed (Op := Op) n).apply evalOp F.realOracle) := by
  obs_eq_by_abstraction (fun k : Key => ((), k))
  refine ⟨?_, ?_⟩
  · simp only [SymEnc.realOracle, OracleReduction.apply, prfPadRed, OracleReduction.stateless,
      PRF.realOracle, OracleReduction.evalAdversaryState]
    rfl
  · intro m k
    simp only [SymEnc.realOracle, prfPadSymEnc, OracleReduction.apply, prfPadRed,
      OracleReduction.stateless, PRF.realOracle, ReductionComp.sample, ReductionComp.query,
      Comp.query, Comp.bind, OracleReduction.evalReduction, ComputableSample.uniformDist_bitVec,
      Dist.pure_bind, Dist.map_map, mapSecond]
    rfl

/-- Hop 3: `prfPadRed n ◇ RF ≈ rfPadOracle n`. -/
private theorem prfPad_rf_obsEq (n : Nat) :
    ObsEq ((prfPadRed (Op := Op) n).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
      (rfPadOracle n) := by
  obs_eq_by_abstraction (fun p : Unit × RFTable (BitVec n) (BitVec n) => p.2)
  refine ⟨rfl, ?_⟩
  intro m ⟨_, tbl⟩
  simp only [OracleReduction.apply, prfPadRed, OracleReduction.stateless, PRF.randomFunctionOracle,
    rfPadOracle, ReductionComp.sample, ReductionComp.query, Comp.query, Comp.bind,
    OracleReduction.evalReduction, Dist.uniformBitVec, Dist.bind_map, Dist.map_bind]
  apply congrArg (Dist.bind (Dist.uniformFin (2 ^ n) (Nat.two_pow_pos n)))
  funext i
  cases RFTable.lookup tbl (BitVec.ofFin i) with
  | some y => rfl
  | none =>
    simp only [ComputableSample.uniformDist_bitVec, Dist.uniformBitVec, Dist.bind_map, Dist.map_map]
    rfl

/-! ### Patarin H-Coefficients Hop: `rfPadOracle n ≈_{q(q-1)/(2·2^n)} idealRandOracle` -/

/-- Decidable check for whether a list contains duplicate elements. -/
private def hasDup {α : Type} [DecidableEq α] : List α → Bool
  | []      => false
  | x :: xs => decide (x ∈ xs) || hasDup xs

/-- Moving an element `r` across a prefix `l` does not change `hasDup`. -/
private theorem hasDup_cons_append {α : Type} [DecidableEq α] (r : α) (l seen : List α) :
    hasDup ((r :: l) ++ seen) = hasDup (l ++ r :: seen) := by
  induction l with
  | nil => simp [hasDup]
  | cons a as ih =>
    simp only [List.cons_append, hasDup]
    have h1 : decide (r ∈ a :: (as ++ seen)) = (decide (r = a) || decide (r ∈ as ++ seen)) := by
      by_cases h : r = a <;> simp [h]
    have h2 : decide (a ∈ as ++ r :: seen) = (decide (a = r) || decide (a ∈ as ++ seen)) := by
      by_cases h : a = r <;> simp [h, List.mem_append, List.mem_cons]
    have hsym : decide (r = a) = decide (a = r) := by
      by_cases h : r = a <;> simp [h, Ne.symm]
    have hih' : hasDup (as ++ r :: seen) = (decide (r ∈ as ++ seen) || hasDup (as ++ seen)) := by
      rw [← ih]; rfl
    rw [hih', h1, h2, hsym]
    cases decide (a = r) <;> cases decide (r ∈ as ++ seen) <;>
      cases decide (a ∈ as ++ seen) <;> cases hasDup (as ++ seen) <;> rfl

/-- Bad transcript predicate for `rfPadOracle`: `true` iff two queries drew the same nonce `r`. -/
private def prfPadBad {n : Nat}
    (τ : Transcript (SymEncSpec (BitVec n) (BitVec n × BitVec n))) : Bool :=
  hasDup (τ.map fun e => e.2.1)

/-- Helper: `Dist.uniformBitVec n` assigns exact probability `1 / 2^n` to any fixed target `x`. -/
private theorem uniformBitVec_eq_prob (n : Nat) (x : BitVec n) :
    (Dist.uniformBitVec n).expect (fun y => if y = x then (1 : Rat) else 0) =
    (1 : Rat) / ((2 ^ n : Nat) : Rat) := by
  rw [Dist.uniformBitVec, Dist.expect_map, Dist.expect_uniformFin]
  have hsum : sumRat ((List.finRange (2 ^ n)).map fun i : Fin (2 ^ n) =>
      if BitVec.ofFin i = x then (1 : Rat) else 0) = 1 := by
    have hnd : (List.finRange (2 ^ n)).Nodup := List.nodup_finRange (2 ^ n)
    have hmem : x.toFin ∈ List.finRange (2 ^ n) := List.mem_finRange x.toFin
    have hgen : ∀ (l : List (Fin (2 ^ n))), l.Nodup → x.toFin ∈ l →
        sumRat (l.map fun i : Fin (2 ^ n) => if BitVec.ofFin i = x then (1 : Rat) else 0) = 1 := by
      intro l hndl hml
      induction l with
      | nil => cases hml
      | cons a as ih =>
        rcases List.nodup_cons.mp hndl with ⟨hanot, hndas⟩
        simp only [List.map_cons, sumRat_cons]
        by_cases ha : BitVec.ofFin a = x
        · have hax : a = x.toFin := by rw [← ha]
          subst hax
          have hz : sumRat (as.map fun i : Fin (2 ^ n) => if BitVec.ofFin i = x then (1 : Rat) else 0) = 0 := by
            have h0 : (as.map fun i : Fin (2 ^ n) => if BitVec.ofFin i = x then (1 : Rat) else 0) =
                as.map fun _ => 0 := by
              apply List.map_congr_left
              intro j hj
              have hne : BitVec.ofFin j ≠ x := by
                intro heq
                have hjEq : j = x.toFin := by
                  have := congrArg BitVec.toFin heq; simpa using this
                exact hanot (hjEq ▸ hj)
              simp [hne]
            rw [h0, sumRat_map_const]; grind
          rw [hz]; simp only [ha, ↓reduceIte]; grind
        · have hmemas : x.toFin ∈ as := by
            rcases List.mem_cons.mp hml with h | h
            · subst h; exact absurd (by simp) ha
            · exact h
          simp only [ha, ↓reduceIte, ih hndas hmemas]; grind
    exact hgen (List.finRange (2 ^ n)) hnd hmem
  rw [hsum]

/-- Helper: `Dist.uniformBitVec n` hits a fixed list `seen` of size `k` with probability `≤ k / 2^n`. -/
private theorem uniformBitVec_mem_le (n : Nat) (seen : List (BitVec n)) :
    (Dist.uniformBitVec n).expect (fun r => if r ∈ seen then (1 : Rat) else 0) ≤
    (seen.length : Rat) / ((2 ^ n : Nat) : Rat) := by
  induction seen with
  | nil =>
    simp only [List.not_mem_nil, ↓reduceIte, Dist.expect_const, List.length_nil]
    rw [Rat.div_def]; grind
  | cons a rest ih =>
    have hpt : ∀ r : BitVec n,
        (if r ∈ a :: rest then (1 : Rat) else 0) ≤
        (if r = a then (1 : Rat) else 0) + (if r ∈ rest then (1 : Rat) else 0) := by
      intro r
      by_cases h1 : r = a <;> by_cases h2 : r ∈ rest <;> simp [h1, h2] <;> grind
    have hle := Dist.expect_mono (Dist.uniformBitVec n) _ _ hpt
    rw [Dist.expect_add, uniformBitVec_eq_prob] at hle
    have hcast : ((rest.length + 1 : Nat) : Rat) = (1 : Rat) + (rest.length : Rat) := by grind
    simp only [List.length_cons, hcast]
    rw [Rat.div_def] at ih hle ⊢
    grind

private theorem dist_expect_le_const {α : Type} (d : Dist α) (f : α → Rat) (c : Rat)
    (h : ∀ x, f x ≤ c) : d.expect f ≤ c := by
  have hm := Dist.expect_mono d f (fun _ => c) h
  rwa [Dist.expect_const] at hm

/-- Exact interpolation probability equality on good (nonce-distinct) transcripts:
for every transcript `τ` whose nonces are pairwise distinct and disjoint from `tbl`,
`interpProbFrom (rfPadOracle n) tbl τ = interpProbFrom (SymEnc.idealRandOracle ...) () τ`! -/
private theorem rfPad_interpProbFrom_eq (n : Nat)
    (τ : Transcript (SymEncSpec (BitVec n) (BitVec n × BitVec n)))
    (tbl : RFTable (BitVec n) (BitVec n))
    (hgood : prfPadBad τ = false)
    (hdisj : ∀ e ∈ τ, RFTable.lookup tbl e.2.1 = none) :
    interpProbFrom (rfPadOracle n) tbl τ =
    interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () τ := by
  induction τ generalizing tbl with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨m, r, c⟩
    have hbadCons : (decide (r ∈ rest.map fun e => e.2.1) || prfPadBad rest) = false := hgood
    have hrNotIn : r ∉ rest.map (fun e => e.2.1) := by
      intro hm
      simp [hm] at hbadCons
    have hgoodRest : prfPadBad rest = false := by
      cases hb : prfPadBad rest
      · rfl
      · simp [hb] at hbadCons
    have hrNone : RFTable.lookup tbl r = none := hdisj ⟨m, (r, c)⟩ (by simp)
    -- Unfold only the top-level step of `interpProbFrom`, keeping `rest` intact
    change (((Dist.uniformBitVec n).bind fun r' =>
          match RFTable.lookup tbl r' with
          | some y => Dist.pure ((r', m ^^^ y), tbl)
          | none   => (Dist.uniformBitVec n).map fun y => ((r', m ^^^ y), (r', y) :: tbl)).expect
        (fun (a', s') => if a' = (r, c) then interpProbFrom (rfPadOracle n) s' rest else 0)) =
      (((ComputableSample.uniformDist (BitVec n × BitVec n)).map fun a => (a, ())).expect
        (fun (a', s') => if a' = (r, c) then
          interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) s' rest else 0))
    rw [ComputableSample.uniformDist_prod, ComputableSample.uniformDist_bitVec,
      Dist.expect_bind, Dist.expect_map, Dist.expect_bind]
    have hL : (fun r' : BitVec n =>
          (match RFTable.lookup tbl r' with
            | some y => Dist.pure ((r', m ^^^ y), tbl)
            | none => (Dist.uniformBitVec n).map fun y => ((r', m ^^^ y), (r', y) :: tbl)).expect
            (fun (a', s') => if a' = (r, c) then interpProbFrom (rfPadOracle n) s' rest else 0)) =
        (fun r' : BitVec n =>
          if r' = r then
            (Dist.uniformBitVec n).expect fun y =>
              if m ^^^ y = c then interpProbFrom (rfPadOracle n) ((r, y) :: tbl) rest else 0
          else 0) := by
      funext r'
      by_cases heq : r' = r
      · subst heq
        simp only [hrNone, Dist.expect_map, Prod.mk.injEq, true_and, ↓reduceIte]
      · simp only [heq, ↓reduceIte]
        cases RFTable.lookup tbl r' with
        | some y => simp [heq]
        | none =>
          simp only [Dist.expect_map, Prod.mk.injEq, heq, false_and, ↓reduceIte, Dist.expect_const]
    have hR : (fun r' : BitVec n =>
          ((Dist.uniformBitVec n).map fun y => (r', y)).expect
            (fun a' => if a' = (r, c) then
              interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest else 0)) =
        (fun r' : BitVec n =>
          if r' = r then
            (Dist.uniformBitVec n).expect fun y =>
              if y = c then
                interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest
              else 0
          else 0) := by
      funext r'
      by_cases heq : r' = r
      · subst heq
        simp only [Dist.expect_map, Prod.mk.injEq, true_and, ↓reduceIte]
      · simp only [heq, ↓reduceIte, Dist.expect_map, Prod.mk.injEq, false_and, Dist.expect_const]
    rw [hL, hR]
    apply congrArg (Dist.expect (Dist.uniformBitVec n))
    funext r'
    by_cases heq : r' = r
    · subst heq
      simp only [↓reduceIte]
      -- On `y = m ^^^ c`, `interpProbFrom (rfPadOracle n) ((r', y) :: tbl) rest` equals RHS by `ih`!
      have hdisj' : ∀ y : BitVec n, ∀ e ∈ rest, RFTable.lookup ((r', y) :: tbl) e.2.1 = none := by
        intro y e he
        have hne : e.2.1 ≠ r' := fun h => hrNotIn (List.mem_map.mpr ⟨e, he, h⟩)
        simp only [RFTable.lookup]
        split
        · next hEq => exact absurd hEq hne
        · exact hdisj e (List.mem_cons_of_mem _ he)
      have hrew : (fun y : BitVec n =>
            if m ^^^ y = c then interpProbFrom (rfPadOracle n) ((r', y) :: tbl) rest else 0) =
          (fun y : BitVec n =>
            if y = m ^^^ c then
              interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest
            else 0) := by
        funext y
        have hiff : (m ^^^ y = c) ↔ (y = m ^^^ c) := by
          constructor
          · intro h; rw [← h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
          · intro h; rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        by_cases hy : y = m ^^^ c
        · subst hy
          have hm : m ^^^ (m ^^^ c) = c := by rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
          simp only [hm, ↓reduceIte]
          exact ih ((r', m ^^^ c) :: tbl) hgoodRest (hdisj' (m ^^^ c))
        · have hm : m ^^^ y ≠ c := fun h => hy (hiff.mp h)
          simp only [hm, hy, ↓reduceIte]
      rw [hrew]
      -- Now both sides equal `(1 / 2^n) * interpProbFrom ideal () rest`!
      have hconstL : (Dist.uniformBitVec n).expect
            (fun y => if y = m ^^^ c then
              interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest else 0) =
          interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest *
            (Dist.uniformBitVec n).expect (fun y => if y = m ^^^ c then (1 : Rat) else 0) := by
        have hf : (fun y : BitVec n => if y = m ^^^ c then
              interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest else 0) =
            (fun y => interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest *
              (if y = m ^^^ c then (1 : Rat) else 0)) := by
          funext y; split <;> grind
        rw [hf]
        rcases (Dist.uniformBitVec n).isFiniteDist with ⟨es, _, _, hexp⟩
        rw [hexp, hexp]; unfold rawExpect
        have h : ∀ l : List (BitVec n × Rat),
            sumRat (l.map fun p => p.2 * (interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest * (if p.1 = m ^^^ c then 1 else 0))) =
            interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest *
              sumRat (l.map fun p => p.2 * if p.1 = m ^^^ c then 1 else 0) := by
          intro l; induction l with | nil => simp | cons a as ih => simp only [List.map_cons, sumRat_cons, ih]; grind
        exact h es
      have hconstR : (Dist.uniformBitVec n).expect
            (fun y => if y = c then
              interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest else 0) =
          interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest *
            (Dist.uniformBitVec n).expect (fun y => if y = c then (1 : Rat) else 0) := by
        have hf : (fun y : BitVec n => if y = c then
              interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest else 0) =
            (fun y => interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest *
              (if y = c then (1 : Rat) else 0)) := by
          funext y; split <;> grind
        rw [hf]
        rcases (Dist.uniformBitVec n).isFiniteDist with ⟨es, _, _, hexp⟩
        rw [hexp, hexp]; unfold rawExpect
        have h : ∀ l : List (BitVec n × Rat),
            sumRat (l.map fun p => p.2 * (interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest * (if p.1 = c then 1 else 0))) =
            interpProbFrom (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) () rest *
              sumRat (l.map fun p => p.2 * if p.1 = c then 1 else 0) := by
          intro l; induction l with | nil => simp | cons a as ih => simp only [List.map_cons, sumRat_cons, ih]; grind
        exact h es
      rw [hconstL, hconstR, uniformBitVec_eq_prob, uniformBitVec_eq_prob]
    · simp [heq]

/-- Probability of triggering a nonce collision in `SymEnc.idealRandOracle` over `m` remaining
queries starting with `seen` previous nonces is at most `sumStepErrFrom (fun k => k / 2^n) seen.length m`. -/
private theorem idealRand_nonceCollision_le (n : Nat) :
    ∀ (m : Nat) (seen : List (BitVec n))
      {OpI : Type} {Op : OracleSpec OpI} (evalOp : OpEval Op)
      (D : AdversaryComp Op (SymEncSpec (BitVec n) (BitVec n × BitVec n)) Bool),
      AdversaryQueryLe (.ofNat m) D →
      (runTranscriptState evalOp
        (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)).queries D ()).expect
        (fun p => if hasDup ((p.2.map fun e => e.2.1) ++ seen) && !hasDup seen then (1 : Rat) else 0) ≤
      sumStepErrFrom (fun k => (k : Rat) / ((2 ^ n : Nat) : Rat)) seen.length m := by
  intro m
  induction m with
  | zero =>
    intro seen OpI Op evalOp D hD
    induction D with
    | pure b =>
      simp only [runTranscriptState, Dist.expect_pure, List.map_nil, List.nil_append,
        Bool.and_not_self, Bool.false_eq_true, ↓reduceIte, sumStepErrFrom]
      grind
    | call i k ih =>
      cases i with
      | oracle _ => exact False.elim (Comp.QueryLe.no_call_zero rfl hD)
      | op p => exact ih (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))
      | rand rd =>
        simp only [runTranscriptState, Dist.expect_bind]
        exact dist_expect_le_const _ _ _ (fun x => ih x (Comp.QueryLe.inv_call_false rfl hD x))
  | succ m' ihm =>
    intro seen OpI Op evalOp D hD
    induction D with
    | pure b =>
      simp only [runTranscriptState, Dist.expect_pure, List.map_nil, List.nil_append,
        Bool.and_not_self, Bool.false_eq_true, ↓reduceIte]
      exact sumStepErrFrom_nonneg _ (fun k => rat_div_nonneg (rat_natCast_nonneg k) (rat_natCast_nonneg (2 ^ n))) _ _
    | call i k ih =>
      cases i with
      | op p => exact ih (evalOp p) (Comp.QueryLe.inv_call_false rfl hD (evalOp p))
      | rand rd =>
        simp only [runTranscriptState, Dist.expect_bind]
        exact dist_expect_le_const _ _ _ (fun x => ih x (Comp.QueryLe.inv_call_false rfl hD x))
      | oracle q₀ =>
        dsimp only [runTranscriptState]
        have hq : (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)).queries q₀ () =
            ((Dist.uniformBitVec n).bind fun r =>
              (Dist.uniformBitVec n).map fun y => ((r, y), ())) := by
          simp only [SymEnc.idealRandOracle, OracleImpl.stateless,
            ComputableSample.uniformDist_prod, ComputableSample.uniformDist_bitVec,
            Dist.map_bind, Dist.map_map]
        rw [Dist.expect_bind, hq]
        dsimp only [Dist.bind, Dist.map, List.map_cons, sumStepErrFrom]
        have hstep : ∀ r : BitVec n,
            ((Dist.uniformBitVec n).expect fun y =>
              (runTranscriptState evalOp
                (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)).queries (k (r, y)) ()).expect
                (fun p => if hasDup ((r :: p.2.map fun e => e.2.1) ++ seen) && !hasDup seen then (1 : Rat) else 0)) ≤
            (if r ∈ seen then (1 : Rat) else 0) +
              sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) (seen.length + 1) m' := by
          intro r
          refine dist_expect_le_const _ _ _ (fun y => ?_)
          by_cases hseenDup : hasDup seen = true
          · simp only [hseenDup, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
              Dist.expect_const]
            have hnn1 : (0 : Rat) ≤ if r ∈ seen then (1 : Rat) else 0 := by split <;> grind
            have hnn2 := sumStepErrFrom_nonneg (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat))
              (fun j => rat_div_nonneg (rat_natCast_nonneg j) (rat_natCast_nonneg (2 ^ n)))
              (seen.length + 1) m'
            grind
          · have hseenF : hasDup seen = false := by cases h : hasDup seen <;> simp_all
            by_cases hr : r ∈ seen
            · simp only [hr, ↓reduceIte]
              have hle1 : (runTranscriptState evalOp
                    (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)).queries (k (r, y)) ()).expect
                    (fun p => if hasDup ((r :: p.2.map fun e => e.2.1) ++ seen) && !hasDup seen then (1 : Rat) else 0) ≤ 1 :=
                dist_expect_le_const _ _ 1 (fun _ => by split <;> grind)
              have hnn2 := sumStepErrFrom_nonneg (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat))
                (fun j => rat_div_nonneg (rat_natCast_nonneg j) (rat_natCast_nonneg (2 ^ n)))
                (seen.length + 1) m'
              grind
            · simp only [hr, ↓reduceIte]
              have hseen' : hasDup (r :: seen) = false := by simp [hasDup, hr, hseenF]
              have hfnEq : (fun p : Bool × Transcript (SymEncSpec (BitVec n) (BitVec n × BitVec n)) =>
                    if hasDup ((r :: p.2.map fun e => e.2.1) ++ seen) && !hasDup seen then (1 : Rat) else 0) =
                  (fun p => if hasDup ((p.2.map fun e => e.2.1) ++ (r :: seen)) && !hasDup (r :: seen) then (1 : Rat) else 0) := by
                funext p
                rw [hasDup_cons_append, hseenF, hseen']
              rw [hfnEq]
              have hih := ihm (r :: seen) evalOp (k (r, y)) (Comp.QueryLe.inv_call_true rfl hD (r, y))
              simp only [List.length_cons] at hih
              grind
        have hle := Dist.expect_mono (Dist.uniformBitVec n)
          (fun r => (Dist.uniformBitVec n).expect fun y =>
            (runTranscriptState evalOp
              (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)).queries (k (r, y)) ()).expect
              (fun p => if hasDup ((r :: p.2.map fun e => e.2.1) ++ seen) && !hasDup seen then (1 : Rat) else 0))
          (fun r => (if r ∈ seen then (1 : Rat) else 0) +
            sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) (seen.length + 1) m')
          hstep
        rw [Dist.expect_add, Dist.expect_const] at hle
        have hmem := uniformBitVec_mem_le n seen
        have hadd : (Dist.uniformBitVec n).expect (fun r => if r ∈ seen then (1 : Rat) else 0) +
              sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) (seen.length + 1) m' ≤
            (seen.length : Rat) / ((2 ^ n : Nat) : Rat) +
              sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) (seen.length + 1) m' := by
          grind
        exact Rat.le_trans hle hadd

/-- **Patarin H-Coefficients Proof**: `rfPadOracle n` is within `(q(q-1)/2) / 2^n` of the ideal
uniform ciphertext oracle against any `q`-query adversary (with **`epsRatio = 0`**!). -/
theorem rfPad_hCoeff_obsClose (n q : Nat) :
    ObsClose (rfPadOracle n) (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n))
      (.ofNat q) (((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat)) := by
  let hspec : HCoeffSpec (rfPadOracle n)
      (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) q := {
    isBad := prfPadBad
    epsBad := ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat)
    epsRatio := 0
    epsRatio_nonneg := by grind
    prob_bad_le := fun evalOp D hD => by
      have h := idealRand_nonceCollision_le n q [] evalOp D hD
      simp only [List.length_nil, List.append_nil, hasDup, Bool.not_false, Bool.and_true] at h
      have hlin := sumStepErr_linear ((1 : Rat) / ((2 ^ n : Nat) : Rat)) q
      have hsumEq : sumStepErrFrom (fun k => (k : Rat) / ((2 ^ n : Nat) : Rat)) 0 q =
          sumStepErr (fun k => (k : Rat) * ((1 : Rat) / ((2 ^ n : Nat) : Rat))) q := by
        unfold sumStepErr
        congr 1; funext k; rw [Rat.div_def, Rat.div_def]; grind
      rw [hsumEq, hlin] at h
      have hdiv : ((q * (q - 1) / 2 : Nat) : Rat) * ((1 : Rat) / ((2 ^ n : Nat) : Rat)) =
          ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [hdiv] at h
      exact h
    good_ratio_le := fun τ _ hgood => by
      have heq : interpProb (rfPadOracle n) τ =
          interpProb (SymEnc.idealRandOracle (BitVec n) (BitVec n × BitVec n)) τ := by
        simp only [interpProb, rfPadOracle, SymEnc.idealRandOracle, OracleImpl.stateless,
          Dist.expect_pure]
        exact rfPad_interpProbFrom_eq n τ [] hgood (fun _ _ => rfl)
      rw [heq]; grind
  }
  intro OpI Op evalOp D hD
  have hobs := obsClose_of_hCoeff hspec evalOp D hD
  dsimp only [hspec] at hobs
  rw [Rat.add_zero] at hobs
  exact hobs

/-- **End-to-End H-Coefficients Proof Tree (`prfPad_indCpaRand_proof`)**:
`SecurePRF F → IndCpaRand (prfPadSymEnc F)` with weight `1` and tight statistical loss `(q(q-1)/2) / 2^n`. -/
def prfPad_indCpaRand_proof {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    IndProof evalOp
      (IndAssumptions.single F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
      WinAssumptions.empty (.ofNat q)
      (IndCpaRand (prfPadSymEnc F)).left (IndCpaRand (prfPadSymEnc F)).right :=
  IndProof.trans ((prfPadRed n).apply evalOp F.realOracle) (.ofNat q)
    (IndProof.ofObsEq (prfPad_real_obsEq F))
    (IndProof.trans ((prfPadRed n).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n))) (.ofNat q)
      (IndProof.reduction (prfPadRed n) (.ofNat q) (.ofNat q) (prfPadRed_queryBound n q)
        (IndProof.assumption () (.ofNat q)))
      (IndProof.trans (rfPadOracle n) (.ofNat q)
        (IndProof.ofObsEq (prfPad_rf_obsEq n))
        (IndProof.obsClose (.ofNat q)
          (((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat))
          (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
          (rfPad_hCoeff_obsClose n q))))

/-- **Master Concrete Security Theorem (`prfPad_indCpaRand_hCoeff_security`)**:
for every `q`-query adversary `D`:
`adv(D, IndCpaRand (prfPadSymEnc F)) ≤ adv(prfPad_prf_red D, SecurePRF F) + (q(q-1)/2) / 2^n`! -/
theorem prfPad_indCpaRand_hCoeff_security {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat)
    (D : AdversaryComp Op (SymEncSpec (BitVec n) (BitVec n × BitVec n)) Bool)
    (hD : AdversaryQueryLe (.ofNat q) D) :
    unsignedAdvantage evalOp D (IndCpaRand (prfPadSymEnc F)).left (IndCpaRand (prfPadSymEnc F)).right ≤
    unsignedAdvantage evalOp ((prfPad_prf_red (Op := Op) n).applyToAdversary D)
      F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) +
    ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
  have hsound := computationalSoundness_ind (prfPad_indCpaRand_proof (evalOp := evalOp) F q) D hD
  have hwin : (compileInd (prfPad_indCpaRand_proof (evalOp := evalOp) F q)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (prfPad_indCpaRand_proof (evalOp := evalOp) F q)).statLoss =
      ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
    dsimp only [prfPad_indCpaRand_proof, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    grind
  have hred : (compileInd (prfPad_indCpaRand_proof (evalOp := evalOp) F q)).indUnsignedSum evalOp D =
      unsignedAdvantage evalOp ((prfPad_prf_red (Op := Op) n).applyToAdversary D)
        F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    dsimp only [IndReductionBundle.indUnsignedSum, IndAssumptions.single,
      prfPad_indCpaRand_proof, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single,
      OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    have h0l : ∀ x : Rat, 0 + x = x := fun x => by grind
    rw [h0, h0, h0, h0l]
    rfl
  rw [hred, hwin, hstat] at hsound
  grind

end HCoeffPrfPad

end ConstructiveReductions.Examples
