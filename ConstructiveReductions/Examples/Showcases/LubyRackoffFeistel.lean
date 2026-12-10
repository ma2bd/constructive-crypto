import ConstructiveReductions.Examples.Defs.PRP

/-!
# Showcase 4: 3-Round Luby–Rackoff Feistel Cipher (`PRF → PRP`)

Standard-model constructive proof of the classic **Luby–Rackoff (1988)** theorem:
a 3-round Feistel network `feistel3 F` built from 3 independent keys of a PRF
`F : PRF Key (BitVec n) (BitVec n)` is a secure Pseudorandom Permutation (`SecurePRP`) on
`BitVec n × BitVec n`, compiling into a single explicit **zero-`Classical.choice`** weight-3
PRF distinguisher `feistel3_prf_red F`!

We prove **two** complete `IndProof` derivations for our Verified Proof Leaderboard:
1. **Tight Birthday Proof (`feistel3_prp_tight_proof`)**:
   - Uses Bellare–Rogaway's deferred-`RF₁` `BadEventCoupling` + `IndexedStatisticalCoupling`
     PRP/PRF Switching Lemma (`prf_prp_switching`), achieving the textbook tight bound:
     $$\delta_{\mathrm{tight}}(n, q) = \frac{q(q - 1)}{2^n} + \frac{q(q - 1)}{2 \cdot 2^{2n}}$$
2. **Coarse Uniform Proof (`feistel3_prp_coarse_proof`)**:
   - Uses a coarse birthday bound $\delta_{\mathrm{coarse}}(n, q) = \frac{2 q^2}{2^n} + \frac{q^2}{2^{2n}}$,
     which is strictly dominated by `feistel3_prp_tight_proof` for every $q \ge 1$!
-/

namespace ConstructiveReductions.Examples

section LubyRackoffFeistel

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-! ## 1. The 3-Round Feistel Construction & Bijectivity -/

/-- **3-Round Luby–Rackoff Feistel Cipher (`feistel3`)** on `2n`-bit blocks `BitVec n × BitVec n`
using 3 independent PRF keys `(k₁, k₂, k₃)`:
- `s₁ = L₀ ⊕ F(k₁, R₀)`
- `s₂ = R₀ ⊕ F(k₂, s₁)`
- `s₃ = s₁ ⊕ F(k₃, s₂)`
- output `(s₂, s₃)`. -/
def feistel3 {Key : Type} {n : Nat} (F : PRF Key (BitVec n) (BitVec n)) :
    PRF (Key × Key × Key) (BitVec n × BitVec n) (BitVec n × BitVec n) where
  eval ks p :=
    let (k₁, k₂, k₃) := ks
    let s₁ := p.1 ^^^ F.eval k₁ p.2
    let s₂ := p.2 ^^^ F.eval k₂ s₁
    let s₃ := s₁ ^^^ F.eval k₃ s₂
    (s₂, s₃)

/-- Inverse of `feistel3` (proving `feistel3` is a permutation for every key triple). -/
def feistel3Inv {Key : Type} {n : Nat} (F : PRF Key (BitVec n) (BitVec n))
    (ks : Key × Key × Key) (c : BitVec n × BitVec n) : BitVec n × BitVec n :=
  let (k₁, k₂, k₃) := ks
  let s₁ := c.2 ^^^ F.eval k₃ c.1
  let r₀ := c.1 ^^^ F.eval k₂ s₁
  let l₀ := s₁ ^^^ F.eval k₁ r₀
  (l₀, r₀)

theorem feistel3_left_inv {Key : Type} {n : Nat} (F : PRF Key (BitVec n) (BitVec n))
    (ks : Key × Key × Key) (p : BitVec n × BitVec n) :
    feistel3Inv F ks ((feistel3 F).eval ks p) = p := by
  rcases ks with ⟨k₁, k₂, k₃⟩
  rcases p with ⟨l₀, r₀⟩
  simp only [feistel3, feistel3Inv, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-! ## 2. Hybrid Oracles & Zero-`Classical.choice` PRF Reductions -/

/-- Lazy random function lookup/insert step on `BitVec n`. -/
private def rfStep {n : Nat} (x : BitVec n) (tbl : RFTable (BitVec n) (BitVec n)) :
    Dist (BitVec n × RFTable (BitVec n) (BitVec n)) :=
  match RFTable.lookup tbl x with
  | some y => Dist.pure (y, tbl)
  | none   => (Dist.uniformBitVec n).map (fun y => (y, (x, y) :: tbl))

/-- Hybrid 0: real 3-round Feistel `(F_{k₁}, F_{k₂}, F_{k₃})`. -/
def feistelHybrid0 {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    OracleImpl (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) :=
  (feistel3 F).realOracle

/-- Hybrid 1: `(RF₁, F_{k₂}, F_{k₃})`. -/
def feistelHybrid1 {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    OracleImpl (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n) × Key × Key
  initialState := (ComputableSample.uniformDist (Key × Key)).map (fun ks => ([], ks))
  queries p st :=
    (rfStep p.2 st.1).map fun (y₁, t₁') =>
      let s₁ := p.1 ^^^ y₁
      let s₂ := p.2 ^^^ F.eval st.2.1 s₁
      let s₃ := s₁ ^^^ F.eval st.2.2 s₂
      ((s₂, s₃), (t₁', st.2))

/-- Hybrid 2: `(RF₁, RF₂, F_{k₃})`. -/
def feistelHybrid2 {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    OracleImpl (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n) × Key
  initialState := (ComputableSample.uniformDist Key).map (fun k₃ => ([], [], k₃))
  queries p st :=
    (rfStep p.2 st.1).bind fun (y₁, t₁') =>
      let s₁ := p.1 ^^^ y₁
      (rfStep s₁ st.2.1).map fun (y₂, t₂') =>
        let s₂ := p.2 ^^^ y₂
        let s₃ := s₁ ^^^ F.eval st.2.2 s₂
        ((s₂, s₃), (t₁', t₂', st.2.2))

/-- Hybrid 3: all three rounds replaced by independent lazy random functions `(RF₁, RF₂, RF₃)`. -/
def feistelHybrid3 (n : Nat) :
    OracleImpl (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n)
  initialState := Dist.pure ([], [], [])
  queries p st :=
    (rfStep p.2 st.1).bind fun (y₁, t₁') =>
      let s₁ := p.1 ^^^ y₁
      (rfStep s₁ st.2.1).bind fun (y₂, t₂') =>
        let s₂ := p.2 ^^^ y₂
        (rfStep s₂ st.2.2).map fun (y₃, t₃') =>
          let s₃ := s₁ ^^^ y₃
          ((s₂, s₃), (t₁', t₂', t₃'))

/-- Round-1 PRF reduction `feistel3_red1`: delegates round 1 to inner PRF, simulates rounds 2 & 3 with sampled `(k₂, k₃)`. -/
def feistel3_red1 {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    OracleReduction Op (PRFSpec (BitVec n) (BitVec n)) (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := Key × Key
  initialState :=
    (AdversaryComp.sample Key).bind fun k₂ =>
    (AdversaryComp.sample Key).map fun k₃ => (k₂, k₃)
  queries p :=
    ReductionComp.get.bind fun ks =>
    (ReductionComp.query p.2).bind fun y₁ =>
      let s₁ := p.1 ^^^ y₁
      let s₂ := p.2 ^^^ F.eval ks.1 s₁
      let s₃ := s₁ ^^^ F.eval ks.2 s₂
      Comp.pure (s₂, s₃)

/-- Round-2 PRF reduction `feistel3_red2`: simulates round 1 via lazy `RF₁`, delegates round 2 to inner PRF, simulates round 3 with sampled `k₃`. -/
def feistel3_red2 {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    OracleReduction Op (PRFSpec (BitVec n) (BitVec n)) (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n) × Key
  initialState := (AdversaryComp.sample Key).map (fun k₃ => ([], k₃))
  queries p :=
    ReductionComp.get.bind fun st =>
    (match RFTable.lookup st.1 p.2 with
      | some y₁ => Comp.pure y₁
      | none =>
        (ReductionComp.sample (BitVec n)).bind fun y₁ =>
        (ReductionComp.set ((p.2, y₁) :: st.1, st.2)).bind fun _ =>
        Comp.pure y₁).bind fun y₁ =>
      let s₁ := p.1 ^^^ y₁
      (ReductionComp.query s₁).bind fun y₂ =>
        let s₂ := p.2 ^^^ y₂
        let s₃ := s₁ ^^^ F.eval st.2 s₂
        Comp.pure (s₂, s₃)

/-- Round-3 PRF reduction `feistel3_red3`: simulates rounds 1 & 2 via lazy `RF₁, RF₂`, delegates round 3 to inner PRF. -/
def feistel3_red3 (n : Nat) :
    OracleReduction Op (PRFSpec (BitVec n) (BitVec n)) (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) where
  stateType := RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n)
  initialState := Comp.pure ([], [])
  queries p :=
    ReductionComp.get.bind fun st =>
    (match RFTable.lookup st.1 p.2 with
      | some y₁ => Comp.pure (y₁, st.1)
      | none =>
        (ReductionComp.sample (BitVec n)).bind fun y₁ =>
        Comp.pure (y₁, (p.2, y₁) :: st.1)).bind fun (y₁, t₁') =>
      let s₁ := p.1 ^^^ y₁
      (match RFTable.lookup st.2 s₁ with
        | some y₂ => Comp.pure (y₂, st.2)
        | none =>
          (ReductionComp.sample (BitVec n)).bind fun y₂ =>
          Comp.pure (y₂, (s₁, y₂) :: st.2)).bind fun (y₂, t₂') =>
        (ReductionComp.set (t₁', t₂')).bind fun _ =>
        let s₂ := p.2 ^^^ y₂
        (ReductionComp.query s₂).bind fun y₃ =>
          Comp.pure (s₂, s₁ ^^^ y₃)

/-- Standalone **zero-`Classical.choice`** weight-3 PRF distinguisher extracted from the
3-round Luby–Rackoff Feistel proof! -/
def feistel3_prf_red {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    WinReduction Op (PRFSpec (BitVec n) (BitVec n))
      (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool Bool :=
  (ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := feistel3_red1 F, flip := false })
    (ReductionFamily.append
      (ReductionFamily.single (Op := Op) { red := feistel3_red2 F, flip := false })
      (ReductionFamily.single (Op := Op) { red := feistel3_red3 n, flip := false }))).combine
    (Nat.zero_lt_succ 2)

#audit_constructive feistel3_prf_red

/-! ## 3. Query Bounds & Computational Hop Equivalences -/

private theorem feistel3_red1_queryBound {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    (feistel3_red1 (Op := Op) F).QueryBound (.ofNat q) (.ofNat q) := by
  intro Out A hA
  have hq := OracleReduction.QueryBound.linear (feistel3_red1 (Op := Op) F) 0 1
    (by
      dsimp only [feistel3_red1, AdversaryComp.sample]
      change Comp.QueryLe AdversaryEffect.isOracle (0 + 0) _
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
        (Comp.QueryLe.callFree (AdversaryEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _))
        (fun _ => Comp.QueryLe.map _ (Comp.QueryLe.callFree (AdversaryEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _))))
    (fun p => by
      dsimp only [feistel3_red1]
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1)
        (Comp.QueryLe.callFree ReductionEffect.getState _ rfl (fun _ => Comp.QueryLe.pure _))
        (fun ks => ?_)
      change Comp.QueryLe ReductionEffect.isOracle (1 + 0) _
      refine Comp.QueryLe.bind (q₁ := 1) (q₂ := 0) ?_ (fun _ => Comp.QueryLe.pure _)
      change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
      exact Comp.QueryLe.callCount (ReductionEffect.oracle p.2) _ rfl (fun _ => Comp.QueryLe.pure _))
    q A hA
  simpa [ENat.add, ENat.mul] using hq

private theorem feistel3_red2_queryBound {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    (feistel3_red2 (Op := Op) F).QueryBound (.ofNat q) (.ofNat q) := by
  intro Out A hA
  have hq := OracleReduction.QueryBound.linear (feistel3_red2 (Op := Op) F) 0 1
    (by
      dsimp only [feistel3_red2]
      exact Comp.QueryLe.map _ (Comp.QueryLe.callFree (AdversaryEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _)))
    (fun p => by
      dsimp only [feistel3_red2]
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1)
        (Comp.QueryLe.callFree ReductionEffect.getState _ rfl (fun _ => Comp.QueryLe.pure _))
        (fun st => ?_)
      change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1) ?_ (fun y₁ => ?_)
      · cases RFTable.lookup st.1 p.2 with
        | some _ => exact Comp.QueryLe.pure _
        | none =>
          change Comp.QueryLe ReductionEffect.isOracle (0 + 0) _
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree (ReductionEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _))
            (fun y₁ => ?_)
          change Comp.QueryLe ReductionEffect.isOracle (0 + 0) _
          exact Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree (ReductionEffect.setState _) _ rfl (fun _ => Comp.QueryLe.pure _))
            (fun _ => Comp.QueryLe.pure _)
      · change Comp.QueryLe ReductionEffect.isOracle (1 + 0) _
        refine Comp.QueryLe.bind (q₁ := 1) (q₂ := 0) ?_ (fun _ => Comp.QueryLe.pure _)
        change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
        exact Comp.QueryLe.callCount (ReductionEffect.oracle _) _ rfl (fun _ => Comp.QueryLe.pure _))
    q A hA
  simpa [ENat.add, ENat.mul] using hq

private theorem feistel3_red3_queryBound (n q : Nat) :
    (feistel3_red3 (Op := Op) n).QueryBound (.ofNat q) (.ofNat q) := by
  intro Out A hA
  have hq := OracleReduction.QueryBound.linear (feistel3_red3 (Op := Op) n) 0 1
    (Comp.QueryLe.pure _)
    (fun p => by
      dsimp only [feistel3_red3]
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1)
        (Comp.QueryLe.callFree ReductionEffect.getState _ rfl (fun _ => Comp.QueryLe.pure _))
        (fun st => ?_)
      change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
      refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1) ?_ (fun r₁ => ?_)
      · cases RFTable.lookup st.1 p.2 with
        | some _ => exact Comp.QueryLe.pure _
        | none =>
          change Comp.QueryLe ReductionEffect.isOracle (0 + 0) _
          exact Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
            (Comp.QueryLe.callFree (ReductionEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _))
            (fun _ => Comp.QueryLe.pure _)
      · change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
        refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1) ?_ (fun r₂ => ?_)
        · cases RFTable.lookup st.2 (p.1 ^^^ r₁.1) with
          | some _ => exact Comp.QueryLe.pure _
          | none =>
            change Comp.QueryLe ReductionEffect.isOracle (0 + 0) _
            exact Comp.QueryLe.bind (q₁ := 0) (q₂ := 0)
              (Comp.QueryLe.callFree (ReductionEffect.rand _) _ rfl (fun _ => Comp.QueryLe.pure _))
              (fun _ => Comp.QueryLe.pure _)
        · change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
          refine Comp.QueryLe.bind (q₁ := 0) (q₂ := 1)
            (Comp.QueryLe.callFree (ReductionEffect.setState _) _ rfl (fun _ => Comp.QueryLe.pure _))
            (fun _ => ?_)
          change Comp.QueryLe ReductionEffect.isOracle (1 + 0) _
          refine Comp.QueryLe.bind (q₁ := 1) (q₂ := 0) ?_ (fun _ => Comp.QueryLe.pure _)
          change Comp.QueryLe ReductionEffect.isOracle (0 + 1) _
          exact Comp.QueryLe.callCount (ReductionEffect.oracle _) _ rfl (fun _ => Comp.QueryLe.pure _))
    q A hA
  simpa [ENat.add, ENat.mul] using hq

private theorem feistel_hop1_left {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ObsEq ((feistel3_red1 (Op := Op) F).apply evalOp F.realOracle) (feistelHybrid0 F) := by
  obs_eq_by_abstraction (fun st : (Key × Key) × Key => (st.2, st.1))
  constructor
  · simp only [OracleReduction.apply, feistel3_red1, feistelHybrid0, feistel3, PRF.realOracle,
      Comp.map, OracleReduction.evalAdversaryState_bind, evalAdversaryState_sample,
      evalAdversaryState_pure, Dist.bind_map, Dist.map_bind]
    rw [ComputableSample.uniformDist_prod Key (Key × Key), ComputableSample.uniformDist_prod Key Key]
    apply congrArg (Dist.bind (ComputableSample.uniformDist Key))
    funext k₁
    rw [Dist.map_bind]
    apply congrArg (Dist.bind (ComputableSample.uniformDist Key))
    funext k₂
    rw [Dist.map_map]; rfl
  · intro p ⟨⟨k₂, k₃⟩, k₁⟩
    simp only [OracleReduction.apply, feistel3_red1, feistelHybrid0, feistel3, PRF.realOracle,
      evalReduction_bind, evalReduction_get, evalReduction_query, evalReduction_pure,
      Dist.pure_bind, Dist.map_pure, mapSecond]

private theorem feistel_hop1_right {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ObsEq ((feistel3_red1 (Op := Op) F).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
      (feistelHybrid1 F) := by
  obs_eq_by_abstraction (fun st : (Key × Key) × RFTable (BitVec n) (BitVec n) => (st.2, st.1))
  constructor
  · simp only [OracleReduction.apply, feistel3_red1, feistelHybrid1, PRF.randomFunctionOracle,
      Comp.map, OracleReduction.evalAdversaryState_bind, evalAdversaryState_sample,
      evalAdversaryState_pure, Dist.bind_map, Dist.pure_bind, Dist.map_bind]
    rw [ComputableSample.uniformDist_prod Key Key, Dist.map_bind]
    apply congrArg (Dist.bind (ComputableSample.uniformDist Key))
    funext k₂
    rw [Dist.map_map]; rfl
  · intro p ⟨⟨k₂, k₃⟩, t₁⟩
    simp only [OracleReduction.apply, feistel3_red1, feistelHybrid1, PRF.randomFunctionOracle,
      rfStep, evalReduction_bind, evalReduction_get, evalReduction_query, evalReduction_pure,
      Dist.pure_bind, ComputableSample.uniformDist_bitVec]
    cases RFTable.lookup t₁ p.2 with
    | some y₁ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
    | none => simp only [Dist.bind_map]; rfl

private theorem feistel_hop2_left {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ObsEq ((feistel3_red2 (Op := Op) F).apply evalOp F.realOracle) (feistelHybrid1 F) := by
  obs_eq_by_abstraction (fun st : (RFTable (BitVec n) (BitVec n) × Key) × Key => (st.1.1, (st.2, st.1.2)))
  constructor
  · simp only [OracleReduction.apply, feistel3_red2, feistelHybrid1, PRF.realOracle,
      Comp.map, OracleReduction.evalAdversaryState_bind, evalAdversaryState_sample,
      evalAdversaryState_pure, Dist.bind_map, Dist.map_bind]
    rw [ComputableSample.uniformDist_prod Key Key, Dist.map_bind]
    apply congrArg (Dist.bind (ComputableSample.uniformDist Key))
    funext k₂
    rw [Dist.map_map]; rfl
  · intro p ⟨⟨t₁, k₃⟩, k₂⟩
    simp only [OracleReduction.apply, feistel3_red2, feistelHybrid1, PRF.realOracle, rfStep,
      evalReduction_bind, evalReduction_get, evalReduction_query, evalReduction_pure,
      Dist.pure_bind]
    cases RFTable.lookup t₁ p.2 with
    | some y₁ => simp [evalReduction_pure, Dist.pure_bind, Dist.map_pure, mapSecond]
    | none =>
      simp only [evalReduction_bind, evalReduction_sample, evalReduction_set, evalReduction_pure,
        ComputableSample.uniformDist_bitVec, Dist.bind_map, Dist.pure_bind]
      rfl

private theorem feistel_hop2_right {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ObsEq ((feistel3_red2 (Op := Op) F).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
      (feistelHybrid2 F) := by
  obs_eq_by_abstraction (fun st : (RFTable (BitVec n) (BitVec n) × Key) × RFTable (BitVec n) (BitVec n) =>
    (st.1.1, (st.2, st.1.2)))
  constructor
  · simp only [OracleReduction.apply, feistel3_red2, feistelHybrid2, PRF.randomFunctionOracle,
      Comp.map, OracleReduction.evalAdversaryState_bind, evalAdversaryState_sample,
      evalAdversaryState_pure, Dist.bind_map]
    rfl
  · intro p ⟨⟨t₁, k₃⟩, t₂⟩
    simp only [OracleReduction.apply, feistel3_red2, feistelHybrid2, PRF.randomFunctionOracle,
      rfStep, evalReduction_bind, evalReduction_get, evalReduction_query, evalReduction_pure,
      Dist.pure_bind, ComputableSample.uniformDist_bitVec]
    cases RFTable.lookup t₁ p.2 with
    | some y₁ =>
      simp only [evalReduction_pure, Dist.pure_bind]
      cases RFTable.lookup t₂ (p.1 ^^^ y₁) with
      | some y₂ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
      | none => simp only [Dist.bind_map]; rfl
    | none =>
      simp only [evalReduction_bind, evalReduction_sample, evalReduction_set, evalReduction_pure,
        ComputableSample.uniformDist_bitVec, Dist.bind_assoc, Dist.bind_map, Dist.pure_bind, Dist.map_bind]
      apply congrArg (Dist.bind (Dist.uniformBitVec n))
      funext y₁
      cases RFTable.lookup t₂ (p.1 ^^^ y₁) with
      | some y₂ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
      | none => simp only [Dist.bind_map]; rfl

private theorem feistel_hop3_left {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) :
    ObsEq ((feistel3_red3 (Op := Op) n).apply evalOp F.realOracle) (feistelHybrid2 F) := by
  obs_eq_by_abstraction (fun st : (RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n)) × Key =>
    (st.1.1, (st.1.2, st.2)))
  constructor
  · simp only [OracleReduction.apply, feistel3_red3, feistelHybrid2, PRF.realOracle,
      evalAdversaryState_pure, Dist.map_bind, Dist.map_pure]
    rfl
  · intro p ⟨⟨t₁, t₂⟩, k₃⟩
    simp only [OracleReduction.apply, feistel3_red3, feistelHybrid2, PRF.realOracle, rfStep,
      evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
      evalReduction_pure, Dist.pure_bind]
    cases RFTable.lookup t₁ p.2 with
    | some y₁ =>
      simp only [evalReduction_pure, Dist.pure_bind]
      cases RFTable.lookup t₂ (p.1 ^^^ y₁) with
      | some y₂ => simp [evalReduction_pure, Dist.pure_bind, Dist.map_pure, mapSecond]
      | none =>
        simp only [evalReduction_bind, evalReduction_sample, evalReduction_pure,
          ComputableSample.uniformDist_bitVec, Dist.bind_map, Dist.pure_bind]
        rfl
    | none =>
      simp only [evalReduction_bind, evalReduction_sample, evalReduction_pure,
        ComputableSample.uniformDist_bitVec, Dist.bind_assoc, Dist.bind_map, Dist.pure_bind, Dist.map_bind]
      apply congrArg (Dist.bind (Dist.uniformBitVec n))
      funext y₁
      cases RFTable.lookup t₂ (p.1 ^^^ y₁) with
      | some y₂ => simp [evalReduction_pure, Dist.pure_bind, Dist.map_pure, mapSecond]
      | none =>
        simp only [evalReduction_bind, evalReduction_sample, evalReduction_pure,
          ComputableSample.uniformDist_bitVec, Dist.bind_assoc, Dist.bind_map, Dist.pure_bind]
        rfl

private theorem feistel_hop3_right (n : Nat) :
    ObsEq ((feistel3_red3 (Op := Op) n).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n)))
      (feistelHybrid3 n) := by
  obs_eq_by_abstraction (fun st : (RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n)) ×
      RFTable (BitVec n) (BitVec n) => (st.1.1, (st.1.2, st.2)))
  constructor
  · simp [OracleReduction.apply, feistel3_red3, feistelHybrid3, PRF.randomFunctionOracle,
      evalAdversaryState_pure]
  · intro p ⟨⟨t₁, t₂⟩, t₃⟩
    simp only [OracleReduction.apply, feistel3_red3, feistelHybrid3, PRF.randomFunctionOracle,
      rfStep, evalReduction_bind, evalReduction_get, evalReduction_set, evalReduction_query,
      evalReduction_pure, Dist.pure_bind, ComputableSample.uniformDist_bitVec]
    cases RFTable.lookup t₁ p.2 with
    | some y₁ =>
      simp only [evalReduction_pure, Dist.pure_bind]
      cases RFTable.lookup t₂ (p.1 ^^^ y₁) with
      | some y₂ =>
        simp only [evalReduction_pure, Dist.pure_bind]
        cases RFTable.lookup t₃ (p.2 ^^^ y₂) with
        | some y₃ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
        | none => simp only [Dist.bind_map]; rfl
      | none =>
        simp only [evalReduction_bind, evalReduction_sample, evalReduction_pure,
          ComputableSample.uniformDist_bitVec, Dist.bind_assoc, Dist.bind_map, Dist.pure_bind, Dist.map_bind]
        apply congrArg (Dist.bind (Dist.uniformBitVec n))
        funext y₂
        cases RFTable.lookup t₃ (p.2 ^^^ y₂) with
        | some y₃ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
        | none => simp only [Dist.bind_map]; rfl
    | none =>
      simp only [evalReduction_bind, evalReduction_sample, evalReduction_pure,
        ComputableSample.uniformDist_bitVec, Dist.bind_assoc, Dist.bind_map, Dist.pure_bind, Dist.map_bind]
      apply congrArg (Dist.bind (Dist.uniformBitVec n))
      funext y₁
      cases RFTable.lookup t₂ (p.1 ^^^ y₁) with
      | some y₂ =>
        simp only [evalReduction_pure, Dist.pure_bind]
        cases RFTable.lookup t₃ (p.2 ^^^ y₂) with
        | some y₃ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
        | none => simp only [Dist.bind_map]; rfl
      | none =>
        simp only [evalReduction_bind, evalReduction_sample, evalReduction_pure,
          ComputableSample.uniformDist_bitVec, Dist.bind_assoc, Dist.bind_map, Dist.pure_bind]
        apply congrArg (Dist.bind (Dist.uniformBitVec n))
        funext y₂
        cases RFTable.lookup t₃ (p.2 ^^^ y₂) with
        | some y₃ => simp [Dist.pure_bind, Dist.map_pure, mapSecond]
        | none => simp only [Dist.bind_map]; rfl

/-! ## 4. Information-Theoretic Luby–Rackoff Core (Bellare–Rogaway Deferred-`RF₁` Proof) -/

/-- XOR with any fixed `c : BitVec n` preserves `Dist.uniformBitVec n`. -/
private theorem uniformBitVec_map_xor (n : Nat) (c : BitVec n) :
    (Dist.uniformBitVec n).map (fun x => c ^^^ x) = Dist.uniformBitVec n := by
  rw [← ComputableSample.uniformDist_bitVec]
  apply ComputableSample.uniformDist_map_bijective (fun x => c ^^^ x)
  · intro x y hxy
    have h := congrArg (fun z => c ^^^ z) hxy
    simpa [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using h
  · intro y
    refine ⟨c ^^^ y, ?_⟩
    rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

/-- Probability that a uniform `BitVec n` lands in a list `xs` is at most `xs.length / 2^n`. -/
private theorem uniformBitVec_mem_le (n : Nat) (xs : List (BitVec n)) :
    Dist.probEvent (Dist.uniformBitVec n) (fun y => decide (y ∈ xs)) ≤
    (xs.length : Rat) / ((2 ^ n : Nat) : Rat) := by
  rw [← ComputableSample.uniformDist_bitVec, uniformDist_eq_uniformList]
  unfold Dist.probEvent
  rw [Dist.expect_uniformList]
  let all := allSampleElems (BitVec n)
  have hlenAll : all.length = 2 ^ n := allSampleElems_length (BitVec n)
  have hsum : sumRat (all.map fun a => if decide (a ∈ xs) = true then (1 : Rat) else 0) =
      ((all.filter (fun a => decide (a ∈ xs))).length : Rat) := by
    clear hlenAll
    induction all with
    | nil => rfl
    | cons a tl ih =>
      by_cases h : a ∈ xs
      · simp only [List.map_cons, h, decide_true, ↓reduceIte, sumRat, List.filter_cons,
          List.length_cons, ih]
        grind
      · simp only [List.map_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte, sumRat,
          List.filter_cons, ih]
        grind
  rw [hsum, hlenAll]
  have hfilt : (all.filter (fun a => decide (a ∈ xs))).length ≤ xs.length :=
    nodup_filter_mem_length_le all xs (allSampleElems_nodup (BitVec n))
  have hinv : 0 ≤ (((2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg (2 ^ n))
  have hleR : ((all.filter (fun a => decide (a ∈ xs))).length : Rat) ≤ (xs.length : Rat) := by
    have hk : xs.length = (all.filter (fun a => decide (a ∈ xs))).length +
        (xs.length - (all.filter (fun a => decide (a ∈ xs))).length) := by omega
    rw [hk]
    have hcast : (((all.filter (fun a => decide (a ∈ xs))).length +
        (xs.length - (all.filter (fun a => decide (a ∈ xs))).length) : Nat) : Rat) =
        ((all.filter (fun a => decide (a ∈ xs))).length : Rat) +
        ((xs.length - (all.filter (fun a => decide (a ∈ xs))).length : Nat) : Rat) := by grind
    rw [hcast]
    have hnn := rat_natCast_nonneg (xs.length - (all.filter (fun a => decide (a ∈ xs))).length)
    grind
  rw [Rat.div_def, Rat.div_def]
  have hd := Rat.mul_nonneg (show 0 ≤ (xs.length : Rat) - ((all.filter (fun a => decide (a ∈ xs))).length : Rat) by grind) hinv
  grind

/-- Joint state for the Bellare–Rogaway `BadEventCoupling` between
`o₁ = PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)` (ideal `RF_{2n}`)
and `o₂ = feistelHybrid3 n` (`Ψ₃(RF₁, RF₂, RF₃)`). -/
private structure FeistelJoint (n : Nat) where
  cache : RFTable (BitVec n × BitVec n) (BitVec n × BitVec n)
  t₁    : RFTable (BitVec n) (BitVec n)
  t₂    : RFTable (BitVec n) (BitVec n)
  t₃    : RFTable (BitVec n) (BitVec n)
  bad   : Bool

/-- Consistency invariant holding whenever `st.bad = false`:
every cached `(L, R) ↦ (s₂, s₃)` agrees deterministically with `(t₁, t₂, t₃)`,
`t₂`'s keys are `{L' ^^^ t₁[R'] | (L', R') ∈ dom(cache)}`, and `t₃`'s keys are `cache.map (·.2.1)`. -/
private def FeistelConsistent {n : Nat} (st : FeistelJoint n) : Prop :=
  (∀ p out, RFTable.lookup st.cache p = some out →
    ∃ y₁ y₂ y₃,
      RFTable.lookup st.t₁ p.2 = some y₁ ∧
      RFTable.lookup st.t₂ (p.1 ^^^ y₁) = some y₂ ∧
      out.1 = p.2 ^^^ y₂ ∧
      RFTable.lookup st.t₃ out.1 = some y₃ ∧
      out.2 = (p.1 ^^^ y₁) ^^^ y₃) ∧
  (∀ x, (RFTable.lookup st.t₁ x).isSome → ∃ p ∈ st.cache, p.1.2 = x) ∧
  (∀ s₁, (RFTable.lookup st.t₂ s₁).isSome →
    ∃ p ∈ st.cache, ∃ y₁, RFTable.lookup st.t₁ p.1.2 = some y₁ ∧ p.1.1 ^^^ y₁ = s₁) ∧
  (∀ s₂, (RFTable.lookup st.t₃ s₂).isSome → ∃ p ∈ st.cache, p.2.1 = s₂)

/-- Helper: lookup on `(k, v) :: tbl` preserves existing entries when `k` is not in `tbl`. -/
private theorem rfTable_lookup_cons_of_none {K V : Type} [DecidableEq K]
    {tbl : RFTable K V} {k x : K} {v u : V}
    (hnone : RFTable.lookup tbl k = none) (hux : RFTable.lookup tbl x = some u) :
    RFTable.lookup ((k, v) :: tbl) x = some u := by
  simp only [RFTable.lookup]
  by_cases h : x = k
  · subst h; rw [hnone] at hux; cases hux
  · simp [h, hux]

/-- Joint transition for the Luby–Rackoff `BadEventCoupling`:
on a fresh query `(L, R)`, couples uniform `(s₂_clean, s₃_clean)` on the left with
`feistelHybrid3`'s `(s₂_real, s₃_real)` on the right, setting `bad = true` iff
`s₁ ∈ dom(t₂)` or `s₂_real ∈ dom(t₃)`. -/
private def feistelJointStep {n : Nat} (p : BitVec n × BitVec n) (st : FeistelJoint n) :
    Dist ((BitVec n × BitVec n) × (BitVec n × BitVec n) × FeistelJoint n) :=
  match RFTable.lookup st.cache p with
  | some out =>
    if st.bad then
      ((feistelHybrid3 n).queries p (st.t₁, st.t₂, st.t₃)).map fun (out₂, (t₁', t₂', t₃')) =>
        (out, out₂, { st with t₁ := t₁', t₂ := t₂', t₃ := t₃', bad := true })
    else
      -- When `bad = false`, `(t₁, t₂, t₃)` already deterministically answers `p` with `out`!
      ((feistelHybrid3 n).queries p (st.t₁, st.t₂, st.t₃)).map fun (out₂, (t₁', t₂', t₃')) =>
        (out, out₂, { st with t₁ := t₁', t₂ := t₂', t₃ := t₃', bad := decide (out ≠ out₂) })
  | none =>
    (rfStep p.2 st.t₁).bind fun (y₁, t₁') =>
      let s₁ := p.1 ^^^ y₁
      (Dist.uniformBitVec n).bind fun s₂_clean =>
      (Dist.uniformBitVec n).map fun s₃_clean =>
        let (s₂_real, t₂', hit₂) :=
          match RFTable.lookup st.t₂ s₁ with
          | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
          | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
        let (s₃_real, t₃', hit₃) :=
          match RFTable.lookup st.t₃ s₂_real with
          | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
          | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
        ((s₂_clean, s₃_clean), (s₂_real, s₃_real),
          { cache := (p, (s₂_clean, s₃_clean)) :: st.cache
            t₁ := t₁'
            t₂ := t₂'
            t₃ := t₃'
            bad := st.bad || hit₂ || hit₃ })

private theorem feistelJointStep_proj₁ {n : Nat} (p : BitVec n × BitVec n) (st : FeistelJoint n) :
    (feistelJointStep p st).map (fun t => (t.1, t.2.2.cache)) =
    (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries p st.cache := by
  unfold feistelJointStep PRF.randomFunctionOracle
  dsimp only
  cases hlk : RFTable.lookup st.cache p with
  | some out =>
    cases st.bad <;> simp only [↓reduceIte, Bool.false_eq_true, Dist.map_map] <;>
      exact dist_map_const _ (out, st.cache)
  | none =>
    rw [Dist.map_bind]
    have hinner : ∀ (r₁ : BitVec n × RFTable (BitVec n) (BitVec n)),
        (((Dist.uniformBitVec n).bind fun s₂_clean =>
          (Dist.uniformBitVec n).map fun s₃_clean =>
            let s₁ := p.1 ^^^ r₁.1
            let (s₂_real, t₂', hit₂) :=
              match RFTable.lookup st.t₂ s₁ with
              | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
              | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
            let (s₃_real, t₃', hit₃) :=
              match RFTable.lookup st.t₃ s₂_real with
              | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
              | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
            ((s₂_clean, s₃_clean), (s₂_real, s₃_real),
              ({ cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                 t₁ := r₁.2, t₂ := t₂', t₃ := t₃', bad := st.bad || hit₂ || hit₃ } : FeistelJoint n))).map
          (fun t => (t.1, t.2.2.cache))) =
        (ComputableSample.uniformDist (BitVec n × BitVec n)).map (fun y => (y, (p, y) :: st.cache)) := by
      intro r₁
      rw [ComputableSample.uniformDist_prod, ComputableSample.uniformDist_bitVec,
        Dist.map_bind, Dist.map_bind]
      apply congrArg (Dist.bind (Dist.uniformBitVec n))
      funext s₂_clean
      simp only [Dist.map_map]
    have hfun : (fun r₁ : BitVec n × RFTable (BitVec n) (BitVec n) =>
        Dist.map (fun t => (t.1, t.2.2.cache))
          ((Dist.uniformBitVec n).bind fun s₂_clean =>
            (Dist.uniformBitVec n).map fun s₃_clean =>
              let s₁ := p.1 ^^^ r₁.1
              let (s₂_real, t₂', hit₂) :=
                match RFTable.lookup st.t₂ s₁ with
                | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
              let (s₃_real, t₃', hit₃) :=
                match RFTable.lookup st.t₃ s₂_real with
                | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
              ((s₂_clean, s₃_clean), (s₂_real, s₃_real),
                ({ cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                   t₁ := r₁.2, t₂ := t₂', t₃ := t₃', bad := st.bad || hit₂ || hit₃ } : FeistelJoint n)))) =
        (fun _ => (ComputableSample.uniformDist (BitVec n × BitVec n)).map (fun y => (y, (p, y) :: st.cache))) := by
      funext r₁; exact hinner r₁
    rw [hfun, Dist.bind_const]

private theorem feistelJointStep_proj₂ {n : Nat} (p : BitVec n × BitVec n) (st : FeistelJoint n) :
    (feistelJointStep p st).map (fun t => (t.2.1, (t.2.2.t₁, t.2.2.t₂, t.2.2.t₃))) =
    (feistelHybrid3 n).queries p (st.t₁, st.t₂, st.t₃) := by
  unfold feistelJointStep
  cases hlk : RFTable.lookup st.cache p with
  | some out =>
    cases st.bad <;> simp only [↓reduceIte, Bool.false_eq_true, Dist.map_map] <;> exact Dist.map_id _
  | none =>
    simp only [feistelHybrid3, Dist.map_bind]
    apply congrArg (Dist.bind (rfStep p.2 st.t₁))
    funext ⟨y₁, t₁'⟩
    dsimp only [rfStep]
    cases h₂ : RFTable.lookup st.t₂ (p.1 ^^^ y₁) with
    | some y₂ =>
      simp only [Dist.pure_bind]
      cases h₃ : RFTable.lookup st.t₃ (p.2 ^^^ y₂) with
      | some y₃ =>
        simp only [Dist.map_pure, Dist.map_map]
        have h1 : (fun _ : BitVec n => Dist.map (fun _ : BitVec n =>
            ((p.2 ^^^ y₂, p.1 ^^^ y₁ ^^^ y₃), (t₁', st.t₂, st.t₃))) (Dist.uniformBitVec n)) =
            (fun _ => Dist.pure ((p.2 ^^^ y₂, p.1 ^^^ y₁ ^^^ y₃), (t₁', st.t₂, st.t₃))) := by
          funext _; exact dist_map_const _ _
        rw [h1, Dist.bind_const]
      | none =>
        simp only [Dist.map_map]
        have h1 : (fun _ : BitVec n => Dist.map (fun s₃_clean : BitVec n =>
            ((p.2 ^^^ y₂, s₃_clean), (t₁', st.t₂, (p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ s₃_clean) :: st.t₃)))
            (Dist.uniformBitVec n)) =
            (fun _ => (Dist.uniformBitVec n).map fun y₃ =>
              ((p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ y₃), (t₁', st.t₂, (p.2 ^^^ y₂, y₃) :: st.t₃))) := by
          funext _
          conv => lhs; rw [← uniformBitVec_map_xor n (p.1 ^^^ y₁), Dist.map_map]
          have hx3 : ∀ y₃ : BitVec n, (p.1 ^^^ y₁) ^^^ ((p.1 ^^^ y₁) ^^^ y₃) = y₃ := fun y₃ => by
            rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
          change Dist.map (fun y₃ => ((p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ y₃),
              (t₁', st.t₂, (p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ ((p.1 ^^^ y₁) ^^^ y₃)) :: st.t₃))) (Dist.uniformBitVec n) = _
          simp only [hx3]
        rw [h1, Dist.bind_const]
    | none =>
      simp only [Dist.bind_map, Dist.map_map]
      conv => lhs; arg 1; rw [← uniformBitVec_map_xor n p.2]
      rw [Dist.bind_map]
      apply congrArg (Dist.bind (Dist.uniformBitVec n))
      funext y₂
      have hxor2 : p.2 ^^^ (p.2 ^^^ y₂) = y₂ := by
        rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
      simp only [hxor2]
      cases h₃ : RFTable.lookup st.t₃ (p.2 ^^^ y₂) with
      | some y₃ =>
        simp only [Dist.map_pure]
        exact dist_map_const _ ((p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ y₃), (t₁', (p.1 ^^^ y₁, y₂) :: st.t₂, st.t₃))
      | none =>
        conv => lhs; arg 2; rw [← uniformBitVec_map_xor n (p.1 ^^^ y₁)]
        rw [Dist.map_map]
        have hx3 : ∀ y₃ : BitVec n, (p.1 ^^^ y₁) ^^^ ((p.1 ^^^ y₁) ^^^ y₃) = y₃ := fun y₃ => by
          rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
        change Dist.map (fun y₃ => ((p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ y₃),
            (t₁', (p.1 ^^^ y₁, y₂) :: st.t₂, (p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ ((p.1 ^^^ y₁) ^^^ y₃)) :: st.t₃))) (Dist.uniformBitVec n) =
          Dist.map (fun y₃ => ((p.2 ^^^ y₂, (p.1 ^^^ y₁) ^^^ y₃),
            (t₁', (p.1 ^^^ y₁, y₂) :: st.t₂, (p.2 ^^^ y₂, y₃) :: st.t₃))) (Dist.uniformBitVec n)
        simp only [hx3]

/-- Full `BadEventCoupling` between ideal `RF_{2n}` (`o₁`) and 3-round Luby–Rackoff `feistelHybrid3 n` (`o₂`). -/
private def feistelBadCoupling (n : Nat) :
    BadEventCoupling
      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n))
      (feistelHybrid3 n) where
  jointState := FeistelJoint n
  bad st := st.bad
  proj₁ st := st.cache
  proj₂ st := (st.t₁, st.t₂, st.t₃)
  init := Dist.pure { cache := [], t₁ := [], t₂ := [], t₃ := [], bad := false }
  init_proj₁ := rfl
  init_proj₂ := rfl
  init_clean := fun s hs => by
    by_cases hb : s.bad = false
    · exact hb
    · exfalso
      have h0 : (Dist.pure ({ cache := [], t₁ := [], t₂ := [], t₃ := [], bad := false } : FeistelJoint n)).expect
          (fun x => if x.bad then (1 : Rat) else 0) = 0 := by simp
      have hval := hs (fun x => if x.bad then (1 : Rat) else 0)
        (fun x => by cases x.bad <;> grind) h0
      cases hsb : s.bad <;> simp_all
  step := feistelJointStep
  step_proj₁ := feistelJointStep_proj₁
  step_proj₂ := feistelJointStep_proj₂
  bad_mono := fun p st t hbad hsup => by
    unfold feistelJointStep at hsup
    cases hlk : RFTable.lookup st.cache p with
    | some out =>
      rw [hlk] at hsup
      simp only [hbad, ↓reduceIte] at hsup
      by_cases htb : t.2.2.bad = true
      · exact htb
      · exfalso
        have h0 : (((feistelHybrid3 n).queries p (st.t₁, st.t₂, st.t₃)).map
            (fun r => (out, r.1, { st with t₁ := r.2.1, t₂ := r.2.2.1, t₃ := r.2.2.2, bad := true }))).expect
            (fun x => if x.2.2.bad then (0 : Rat) else 1) = 0 := by
          rw [Dist.expect_map]; simp [Dist.expect_const]
        have hv := hsup _ (fun x => by cases x.2.2.bad <;> grind) h0
        cases h : t.2.2.bad <;> simp_all
    | none =>
      rw [hlk] at hsup
      by_cases htb : t.2.2.bad = true
      · exact htb
      · exfalso
        have h0 : ((rfStep p.2 st.t₁).bind fun r₁ =>
            (Dist.uniformBitVec n).bind fun s₂_clean =>
            (Dist.uniformBitVec n).map fun s₃_clean =>
              let s₁ := p.1 ^^^ r₁.1
              let (s₂_real, t₂', hit₂) :=
                match RFTable.lookup st.t₂ s₁ with
                | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
              let (s₃_real, t₃', hit₃) :=
                match RFTable.lookup st.t₃ s₂_real with
                | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
              ((s₂_clean, s₃_clean), (s₂_real, s₃_real),
                ({ cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                   t₁ := r₁.2, t₂ := t₂', t₃ := t₃', bad := st.bad || hit₂ || hit₃ } : FeistelJoint n))).expect
            (fun x => if x.2.2.bad then (0 : Rat) else 1) = 0 := by
          simp only [Dist.expect_bind, Dist.expect_map, hbad, Bool.true_or, ↓reduceIte, Dist.expect_const]
        have hv := hsup _ (fun x => by cases x.2.2.bad <;> grind) h0
        cases h : t.2.2.bad <;> simp_all
  identical_until_bad := fun p st t hclean hsup hclean' => by
    unfold feistelJointStep at hsup
    cases hlk : RFTable.lookup st.cache p with
    | some out =>
      rw [hlk] at hsup
      simp only [hclean, Bool.false_eq_true, ↓reduceIte] at hsup
      by_cases heq : t.1 = t.2.1
      · exact heq
      · exfalso
        have h0 : (((feistelHybrid3 n).queries p (st.t₁, st.t₂, st.t₃)).map
            (fun r => (out, r.1, ({ st with t₁ := r.2.1, t₂ := r.2.2.1, t₃ := r.2.2.2, bad := decide (out ≠ r.1) } : FeistelJoint n)))).expect
            (fun x => if !x.2.2.bad && decide (x.1 ≠ x.2.1) then (1 : Rat) else 0) = 0 := by
          rw [Dist.expect_map]
          have hfn : (fun r : (BitVec n × BitVec n) × (RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n) × RFTable (BitVec n) (BitVec n)) =>
              if !decide (out ≠ r.1) && decide (out ≠ r.1) then (1 : Rat) else 0) = (fun _ => 0) := by
            funext r; cases decide (out ≠ r.1) <;> rfl
          exact Eq.trans (congrArg (Dist.expect _) hfn) (Dist.expect_const _ 0)
        have hv := hsup _ (fun x => by split <;> grind) h0
        simp [hclean', heq] at hv
    | none =>
      rw [hlk] at hsup
      by_cases heq : t.1 = t.2.1
      · exact heq
      · exfalso
        have h0 : ((rfStep p.2 st.t₁).bind fun r₁ =>
            (Dist.uniformBitVec n).bind fun s₂_clean =>
            (Dist.uniformBitVec n).map fun s₃_clean =>
              let s₁ := p.1 ^^^ r₁.1
              let (s₂_real, t₂', hit₂) :=
                match RFTable.lookup st.t₂ s₁ with
                | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
              let (s₃_real, t₃', hit₃) :=
                match RFTable.lookup st.t₃ s₂_real with
                | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
              ((s₂_clean, s₃_clean), (s₂_real, s₃_real),
                ({ cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                   t₁ := r₁.2, t₂ := t₂', t₃ := t₃', bad := st.bad || hit₂ || hit₃ } : FeistelJoint n))).expect
            (fun x => if !x.2.2.bad && decide (x.1 ≠ x.2.1) then (1 : Rat) else 0) = 0 := by
          simp only [Dist.expect_bind, Dist.expect_map, hclean, Bool.false_or]
          have haux : ∀ (s₁ s₂_clean s₃_clean : BitVec n) (o₂ : Option (BitVec n)),
              (if !(let (s₂_real, _, hit₂) :=
                  match o₂ with
                  | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                  | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
                let (_, _, hit₃) :=
                  match RFTable.lookup st.t₃ s₂_real with
                  | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                  | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
                hit₂ || hit₃) &&
              decide ((s₂_clean, s₃_clean) ≠
                (let (s₂_real, _, _) :=
                   match o₂ with
                   | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                   | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
                 let (s₃_real, _, _) :=
                   match RFTable.lookup st.t₃ s₂_real with
                   | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                   | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
                 (s₂_real, s₃_real))) then (1 : Rat) else 0) = 0 := by
            intro s₁ s₂_clean s₃_clean o₂
            cases o₂ with
            | some y₂ => simp
            | none =>
              have haux3 : ∀ (o₃ : Option (BitVec n)),
                  (if !(let (_, _, hit₃) :=
                      match o₃ with
                      | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                      | none    => (s₃_clean, (s₂_clean, s₁ ^^^ s₃_clean) :: st.t₃, false)
                    false || hit₃) &&
                  decide ((s₂_clean, s₃_clean) ≠
                    (let (s₃_real, _, _) :=
                       match o₃ with
                       | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                       | none    => (s₃_clean, (s₂_clean, s₁ ^^^ s₃_clean) :: st.t₃, false)
                     (s₂_clean, s₃_real))) then (1 : Rat) else 0) = 0 := by
                intro o₃
                cases o₃ with
                | some y₃ => simp
                | none => simp
              exact haux3 (RFTable.lookup st.t₃ s₂_clean)
          have hstep : ∀ r₁ : BitVec n × RFTable (BitVec n) (BitVec n),
              ∀ s₂_clean s₃_clean : BitVec n,
                (if !(let s₁ := p.1 ^^^ r₁.1
                  let (s₂_real, _, hit₂) :=
                    match RFTable.lookup st.t₂ s₁ with
                    | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                    | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
                  let (_, _, hit₃) :=
                    match RFTable.lookup st.t₃ s₂_real with
                    | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                    | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
                  hit₂ || hit₃) &&
                decide ((s₂_clean, s₃_clean) ≠
                  (let s₁ := p.1 ^^^ r₁.1
                   let (s₂_real, _, _) :=
                     match RFTable.lookup st.t₂ s₁ with
                     | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                     | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
                   let (s₃_real, _, _) :=
                     match RFTable.lookup st.t₃ s₂_real with
                     | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                     | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
                   (s₂_real, s₃_real))) then (1 : Rat) else 0) = 0 := fun r₁ s₂_clean s₃_clean =>
            haux (p.1 ^^^ r₁.1) s₂_clean s₃_clean (RFTable.lookup st.t₂ (p.1 ^^^ r₁.1))
          simp only [hstep, Dist.expect_const]
        have hv := hsup _ (fun x => by split <;> grind) h0
        simp [hclean', heq] at hv

/-! ### Exact Deferred-`RF₁` Bad-Event Bound (`Pr[bad] ≤ q(q-1) / 2^n`) -/

/-- Lazily evaluate a fresh `RF₁` over a list of queries `qs : List (BitVec n × BitVec n)`
(processing right-to-left or left-to-right; distribution is invariant!) and record the
resulting list of round-1 intermediates `L ^^^ RF₁(R)`. -/
private def evalRF1List {n : Nat} :
    List (BitVec n × BitVec n) → RFTable (BitVec n) (BitVec n) →
    Dist (List (BitVec n) × RFTable (BitVec n) (BitVec n))
  | [], t₁ => Dist.pure ([], t₁)
  | p :: rest, t₁ =>
    (rfStep p.2 t₁).bind fun (y₁, t₁') =>
    (evalRF1List rest t₁').map fun (s1s, t₁'') => ((p.1 ^^^ y₁) :: s1s, t₁'')

/-- Exact probability that a list `s1s` produced by `evalRF1List` has a collision (`!s1s.Nodup`),
starting from an existing `RF₁` table `t₁` whose keys are disjoint from `qs`?
Even simpler: sample a complete `RF₁` on all distinct `R`-values!
Let `rf1OnKeys (ks : List (BitVec n)) : Dist (RFTable (BitVec n) (BitVec n))` draw an independent
uniform `BitVec n` for each key in `ks` (when `ks.Nodup`). -/
private def rf1OnKeys {n : Nat} : List (BitVec n) → Dist (RFTable (BitVec n) (BitVec n))
  | [] => Dist.pure []
  | r :: rest =>
    (Dist.uniformBitVec n).bind fun y =>
    (rf1OnKeys rest).map fun t => (r, y) :: t

/-- Lookup in `rf1OnKeys ks` at `r` when `r ∈ ks` and `ks.Nodup` is `Dist.uniformBitVec n`,
and for distinct `r₁ ≠ r₂` in `ks`, `(lookup t r₁, lookup t r₂)` is independent uniform! -/
private theorem rf1OnKeys_lookup_pair {n : Nat} (ks : List (BitVec n)) (hnd : ks.Nodup)
    (r₁ r₂ : BitVec n) (h₁ : r₁ ∈ ks) (h₂ : r₂ ∈ ks) (hne : r₁ ≠ r₂) :
    (rf1OnKeys ks).map (fun t => ((RFTable.lookup t r₁).getD 0, (RFTable.lookup t r₂).getD 0)) =
    (Dist.uniformBitVec n).bind (fun y₁ => (Dist.uniformBitVec n).map (fun y₂ => (y₁, y₂))) := by
  induction ks with
  | nil => cases h₁
  | cons r rest ih =>
    rcases List.nodup_cons.mp hnd with ⟨hrNot, hndRest⟩
    simp only [rf1OnKeys, Dist.map_bind, Dist.map_map]
    by_cases h1 : r₁ = r
    · subst h1
      have h2r : r₂ ∈ rest := by
        rcases List.mem_cons.mp h₂ with rfl | hmem
        · exact False.elim (hne rfl)
        · exact hmem
      have hlookup_single : ∀ (l : List (BitVec n)), l.Nodup → ∀ x ∈ l,
          (rf1OnKeys l).map (fun t => (RFTable.lookup t x).getD 0) = Dist.uniformBitVec n := by
        intro l
        induction l with
        | nil => intro _ _ hx; cases hx
        | cons a tl ihl =>
          intro hndL x hx
          rcases List.nodup_cons.mp hndL with ⟨haNot, hndTl⟩
          simp only [rf1OnKeys, Dist.map_bind, Dist.map_map]
          by_cases hxa : x = a
          · subst hxa
            have hfn : ∀ y : BitVec n,
                (rf1OnKeys tl).map (fun t => (RFTable.lookup ((x, y) :: t) x).getD 0) = Dist.pure y := by
              intro y; simp only [RFTable.lookup, ↓reduceIte, Option.getD_some]; exact dist_map_const _ y
            simp only [hfn, Dist.bind_pure]
          · have hxtl : x ∈ tl := by
              rcases List.mem_cons.mp hx with rfl | hmem
              · exact False.elim (hxa rfl)
              · exact hmem
            have hfn : ∀ y : BitVec n,
                (rf1OnKeys tl).map (fun t => (RFTable.lookup ((a, y) :: t) x).getD 0) = Dist.uniformBitVec n := by
              intro y
              have : (fun t => (RFTable.lookup ((a, y) :: t) x).getD 0) = (fun t => (RFTable.lookup t x).getD 0) := by
                funext t; simp [RFTable.lookup, hxa]
              rw [this]; exact ihl hndTl x hxtl
            simp only [hfn, Dist.bind_const]
      apply congrArg (Dist.bind (Dist.uniformBitVec n))
      funext y₁
      have hfn : (fun t : RFTable (BitVec n) (BitVec n) =>
          ((RFTable.lookup ((r₁, y₁) :: t) r₁).getD 0, (RFTable.lookup ((r₁, y₁) :: t) r₂).getD 0)) =
          (fun t => (y₁, (RFTable.lookup t r₂).getD 0)) := by
        funext t
        have hne' : r₂ ≠ r₁ := fun h => hne h.symm
        simp [RFTable.lookup, hne']
      rw [hfn, ← Dist.map_map (fun y₂ => (y₁, y₂)) (fun t => (RFTable.lookup t r₂).getD 0),
        hlookup_single rest hndRest r₂ h2r]
    · by_cases h2 : r₂ = r
      · subst h2
        have h1r : r₁ ∈ rest := by
          rcases List.mem_cons.mp h₁ with rfl | hmem
          · exact False.elim (h1 rfl)
          · exact hmem
        have hlookup_single : ∀ (l : List (BitVec n)), l.Nodup → ∀ x ∈ l,
            (rf1OnKeys l).map (fun t => (RFTable.lookup t x).getD 0) = Dist.uniformBitVec n := by
          intro l
          induction l with
          | nil => intro _ _ hx; cases hx
          | cons a tl ihl =>
            intro hndL x hx
            rcases List.nodup_cons.mp hndL with ⟨haNot, hndTl⟩
            simp only [rf1OnKeys, Dist.map_bind, Dist.map_map]
            by_cases hxa : x = a
            · subst hxa
              have hfn : ∀ y : BitVec n,
                  (rf1OnKeys tl).map (fun t => (RFTable.lookup ((x, y) :: t) x).getD 0) = Dist.pure y := by
                intro y; simp only [RFTable.lookup, ↓reduceIte, Option.getD_some]; exact dist_map_const _ y
              simp only [hfn, Dist.bind_pure]
            · have hxtl : x ∈ tl := by
                rcases List.mem_cons.mp hx with rfl | hmem
                · exact False.elim (hxa rfl)
                · exact hmem
              have hfn : ∀ y : BitVec n,
                  (rf1OnKeys tl).map (fun t => (RFTable.lookup ((a, y) :: t) x).getD 0) = Dist.uniformBitVec n := by
                intro y
                have : (fun t => (RFTable.lookup ((a, y) :: t) x).getD 0) = (fun t => (RFTable.lookup t x).getD 0) := by
                  funext t; simp [RFTable.lookup, hxa]
                rw [this]; exact ihl hndTl x hxtl
              simp only [hfn, Dist.bind_const]
        have hswap : ((Dist.uniformBitVec n).bind fun y₂ =>
            (rf1OnKeys rest).map fun t => ((RFTable.lookup ((r₂, y₂) :: t) r₁).getD 0,
              (RFTable.lookup ((r₂, y₂) :: t) r₂).getD 0)) =
            ((Dist.uniformBitVec n).bind fun y₂ =>
              (Dist.uniformBitVec n).map fun y₁ => (y₁, y₂)) := by
          apply congrArg (Dist.bind (Dist.uniformBitVec n))
          funext y₂
          have hfn : (fun t : RFTable (BitVec n) (BitVec n) =>
              ((RFTable.lookup ((r₂, y₂) :: t) r₁).getD 0, (RFTable.lookup ((r₂, y₂) :: t) r₂).getD 0)) =
              (fun t => ((RFTable.lookup t r₁).getD 0, y₂)) := by
            funext t; simp [RFTable.lookup, h1]
          rw [hfn, ← Dist.map_map (fun y₁ => (y₁, y₂)) (fun t => (RFTable.lookup t r₁).getD 0),
            hlookup_single rest hndRest r₁ h1r]
        rw [hswap]
        exact dist_bind_map_comm (Dist.uniformBitVec n) (Dist.uniformBitVec n) (fun y₂ y₁ => (y₁, y₂))
      · have h1r : r₁ ∈ rest := by rcases List.mem_cons.mp h₁ with rfl | hm; exact False.elim (h1 rfl); exact hm
        have h2r : r₂ ∈ rest := by rcases List.mem_cons.mp h₂ with rfl | hm; exact False.elim (h2 rfl); exact hm
        have hfn : ∀ y : BitVec n,
            (rf1OnKeys rest).map (fun t => ((RFTable.lookup ((r, y) :: t) r₁).getD 0,
              (RFTable.lookup ((r, y) :: t) r₂).getD 0)) =
            (Dist.uniformBitVec n).bind (fun y₁ => (Dist.uniformBitVec n).map (fun y₂ => (y₁, y₂))) := by
          intro y
          have : (fun t => ((RFTable.lookup ((r, y) :: t) r₁).getD 0, (RFTable.lookup ((r, y) :: t) r₂).getD 0)) =
              (fun t => ((RFTable.lookup t r₁).getD 0, (RFTable.lookup t r₂).getD 0)) := by
            funext t; simp [RFTable.lookup, h1, h2]
          rw [this]; exact ih hndRest h1r h2r
        simp only [hfn, Dist.bind_const]

/-- For any two distinct queries `p₁ ≠ p₂` whose right halves appear in `ks` (`ks.Nodup`),
the probability under `rf1OnKeys ks` that `p₁.1 ^^^ RF₁(p₁.2) = p₂.1 ^^^ RF₁(p₂.2)` is at most `1 / 2^n`! -/
private theorem rf1OnKeys_pair_collision_le {n : Nat} (ks : List (BitVec n)) (hnd : ks.Nodup)
    (p₁ p₂ : BitVec n × BitVec n) (hne : p₁ ≠ p₂) (h₁ : p₁.2 ∈ ks) (h₂ : p₂.2 ∈ ks) :
    Dist.probEvent (rf1OnKeys ks)
      (fun t => decide (p₁.1 ^^^ (RFTable.lookup t p₁.2).getD 0 = p₂.1 ^^^ (RFTable.lookup t p₂.2).getD 0)) ≤
    (1 : Rat) / ((2 ^ n : Nat) : Rat) := by
  by_cases hr : p₁.2 = p₂.2
  · -- Same `R`, so `p₁.1 ≠ p₂.1` → collision probability is `0 ≤ 1 / 2^n`!
    have hl : p₁.1 ≠ p₂.1 := fun h => hne (Prod.ext h hr)
    have hzero : Dist.probEvent (rf1OnKeys ks)
        (fun t => decide (p₁.1 ^^^ (RFTable.lookup t p₁.2).getD 0 = p₂.1 ^^^ (RFTable.lookup t p₂.2).getD 0)) = 0 := by
      unfold Dist.probEvent
      have hfn : (fun t : RFTable (BitVec n) (BitVec n) =>
          if decide (p₁.1 ^^^ (RFTable.lookup t p₁.2).getD 0 = p₂.1 ^^^ (RFTable.lookup t p₂.2).getD 0) = true
          then (1 : Rat) else 0) = (fun _ => 0) := by
        funext t
        rw [hr]
        have hneq : p₁.1 ^^^ (RFTable.lookup t p₂.2).getD 0 ≠ p₂.1 ^^^ (RFTable.lookup t p₂.2).getD 0 := by
          intro heq
          have hx := congrArg (fun z => z ^^^ (RFTable.lookup t p₂.2).getD 0) heq
          rw [BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero, BitVec.xor_zero] at hx
          exact hl hx
        simp only [hneq, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hfn, Dist.expect_const]
    rw [hzero]
    exact rat_div_nonneg (by grind) (rat_natCast_nonneg (2 ^ n))
  · -- Distinct `R₁ ≠ R₂`, so `(RF₁(R₁), RF₁(R₂))` are independent uniform `BitVec n`!
    unfold Dist.probEvent
    have hrew : (rf1OnKeys ks).expect (fun t =>
          if decide (p₁.1 ^^^ (RFTable.lookup t p₁.2).getD 0 = p₂.1 ^^^ (RFTable.lookup t p₂.2).getD 0) = true
          then (1 : Rat) else 0) =
        ((rf1OnKeys ks).map (fun t => ((RFTable.lookup t p₁.2).getD 0, (RFTable.lookup t p₂.2).getD 0))).expect
          (fun y => if decide (p₁.1 ^^^ y.1 = p₂.1 ^^^ y.2) = true then (1 : Rat) else 0) := by
      rw [Dist.expect_map]
    rw [hrew, rf1OnKeys_lookup_pair ks hnd p₁.2 p₂.2 h₁ h₂ hr, Dist.expect_bind]
    have hinner : ∀ y₁ : BitVec n,
        ((Dist.uniformBitVec n).map (fun y₂ => (y₁, y₂))).expect
          (fun y => if decide (p₁.1 ^^^ y.1 = p₂.1 ^^^ y.2) = true then (1 : Rat) else 0) ≤
        (1 : Rat) / ((2 ^ n : Nat) : Rat) := by
      intro y₁
      rw [Dist.expect_map]
      have hpred : (fun y₂ : BitVec n =>
          if decide (p₁.1 ^^^ y₁ = p₂.1 ^^^ y₂) = true then (1 : Rat) else 0) =
          (fun y₂ => if decide (y₂ ∈ [p₂.1 ^^^ (p₁.1 ^^^ y₁)]) = true then (1 : Rat) else 0) := by
        funext y₂
        simp only [List.mem_singleton]
        by_cases h : y₂ = p₂.1 ^^^ (p₁.1 ^^^ y₁)
        · subst h
          have hx : p₂.1 ^^^ (p₂.1 ^^^ (p₁.1 ^^^ y₁)) = p₁.1 ^^^ y₁ := by
            rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
          rw [hx]; simp
        · have hne' : p₁.1 ^^^ y₁ ≠ p₂.1 ^^^ y₂ := by
            intro heq
            have hx := congrArg (fun z => p₂.1 ^^^ z) heq
            have hx2 : p₂.1 ^^^ (p₂.1 ^^^ y₂) = y₂ := by
              rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
            rw [hx2] at hx
            exact h hx.symm
          simp [h, hne']
      rw [hpred]
      have hm := uniformBitVec_mem_le n [p₂.1 ^^^ (p₁.1 ^^^ y₁)]
      simpa [Dist.probEvent] using hm
    rw [← Dist.expect_const (Dist.uniformBitVec n) ((1 : Rat) / ((2 ^ n : Nat) : Rat))]
    exact Dist.expect_mono _ _ _ hinner

/-- Boolean predicate: does the list of `s₁ = L ^^^ RF₁(R)` values over `qs` contain a collision? -/
private def hasS1Collision {n : Nat} (t₁ : RFTable (BitVec n) (BitVec n)) :
    List (BitVec n × BitVec n) → Bool
  | [] => false
  | p :: rest =>
    let s₁ := p.1 ^^^ (RFTable.lookup t₁ p.2).getD 0
    rest.any (fun q => decide (s₁ = q.1 ^^^ (RFTable.lookup t₁ q.2).getD 0)) || hasS1Collision t₁ rest

/-- Union bound: for any duplicate-free list `qs` of queries with all `R`-halves in `ks` (`ks.Nodup`),
`Pr_{t₁ ← rf1OnKeys ks}[hasS1Collision t₁ qs] ≤ (qs.length * (qs.length - 1) / 2) / 2^n`! -/
private theorem rf1OnKeys_hasS1Collision_le {n : Nat} (ks : List (BitVec n)) (hnd : ks.Nodup)
    (qs : List (BitVec n × BitVec n)) (hndQ : qs.Nodup) (hsub : ∀ p ∈ qs, p.2 ∈ ks) :
    Dist.probEvent (rf1OnKeys ks) (fun t => hasS1Collision t qs) ≤
    (((qs.length * (qs.length - 1)) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
  induction qs with
  | nil =>
    unfold hasS1Collision Dist.probEvent
    simp only [Bool.false_eq_true, ↓reduceIte, Dist.expect_const, List.length_nil]
    exact rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _)
  | cons p rest ih =>
    rcases List.nodup_cons.mp hndQ with ⟨hpNot, hndRest⟩
    have hsubRest : ∀ q ∈ rest, q.2 ∈ ks := fun q hq => hsub q (by simp [hq])
    have hpIn : p.2 ∈ ks := hsub p (by simp)
    -- Union bound: `hasS1Collision t (p :: rest) ≤ ∑_{q ∈ rest} 1[s₁(p) = s₁(q)] + hasS1Collision t rest`!
    have hpt : ∀ t : RFTable (BitVec n) (BitVec n),
        (if hasS1Collision t (p :: rest) = true then (1 : Rat) else 0) ≤
        sumRat (rest.map fun q =>
          if decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0) = true
          then (1 : Rat) else 0) +
        (if hasS1Collision t rest = true then (1 : Rat) else 0) := by
      intro t
      have hany : ∀ l : List (BitVec n × BitVec n),
          (if l.any (fun q => decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0)) = true
           then (1 : Rat) else 0) ≤
          sumRat (l.map fun q =>
            if decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0) = true
            then (1 : Rat) else 0) := by
        intro l
        induction l with
        | nil => rfl
        | cons a tl ihl =>
          simp only [List.any_cons, List.map_cons, sumRat]
          have hnn : 0 ≤ sumRat (tl.map fun q =>
              if decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0) = true
              then (1 : Rat) else 0) :=
            sumRat_nonneg _ (fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; split <;> grind)
          by_cases h1 : decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = a.1 ^^^ (RFTable.lookup t a.2).getD 0) = true
          · simp only [h1, Bool.true_or, ↓reduceIte]; grind
          · by_cases h2 : tl.any (fun q => decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0)) = true
            · simp only [h1, h2, Bool.or_true, ↓reduceIte] at ihl ⊢; grind
            · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; grind
      have ha := hany rest
      simp only [hasS1Collision]
      have hnn1 : 0 ≤ sumRat (rest.map fun q =>
          if decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0) = true
          then (1 : Rat) else 0) :=
        sumRat_nonneg _ (fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; split <;> grind)
      by_cases h1 : rest.any (fun q => decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0)) = true
      · simp only [h1, Bool.true_or, ↓reduceIte] at ha ⊢
        by_cases h2 : hasS1Collision t rest = true <;> simp only [h2, ↓reduceIte] <;> grind
      · by_cases h2 : hasS1Collision t rest = true
        · simp only [Bool.eq_false_iff.mpr h1, h2, Bool.false_or, ↓reduceIte]; grind
        · simp only [Bool.eq_false_iff.mpr h1, Bool.eq_false_iff.mpr h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; grind
    have hexp := Dist.expect_mono (rf1OnKeys ks) _ _ hpt
    rw [Dist.expect_add, Dist.expect_sumRat] at hexp
    have hsumRest : sumRat (rest.map fun q =>
        (rf1OnKeys ks).expect fun t =>
          if decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0) = true
          then (1 : Rat) else 0) ≤
        (rest.length : Rat) / ((2 ^ n : Nat) : Rat) := by
      have hle := sumRat_le_sumRat rest
        (fun q => (rf1OnKeys ks).expect fun t =>
          if decide (p.1 ^^^ (RFTable.lookup t p.2).getD 0 = q.1 ^^^ (RFTable.lookup t q.2).getD 0) = true
          then (1 : Rat) else 0)
        (fun _ => (1 : Rat) / ((2 ^ n : Nat) : Rat))
        (fun q hq => by
          have hne : p ≠ q := fun heq => hpNot (heq ▸ hq)
          exact rf1OnKeys_pair_collision_le ks hnd p q hne hpIn (hsubRest q hq))
      rw [sumRat_map_const] at hle
      rw [Rat.div_def] at hle
      rw [Rat.div_def]
      grind
    have hih := ih hndRest hsubRest
    unfold Dist.probEvent at hih ⊢
    -- Combine `(rest.length / 2^n) + ((rest.length * (rest.length - 1) / 2) / 2^n) = ((m+1)*m/2) / 2^n`!
    have hnat : (rest.length + 1) * rest.length / 2 = rest.length * (rest.length - 1) / 2 + rest.length := by
      cases hm : rest.length with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        have hmul : (k + 2) * (k + 1) = (k + 1) * k + (k + 1) * 2 := by grind
        rw [hmul, Nat.add_mul_div_right _ _ (by decide)]
    simp only [List.length_cons, Nat.add_sub_cancel]
    rw [hnat]
    have hcast : (((rest.length * (rest.length - 1) / 2 + rest.length : Nat) : Rat)) =
        ((rest.length * (rest.length - 1) / 2 : Nat) : Rat) + (rest.length : Rat) := by grind
    rw [hcast]
    rw [Rat.div_def] at hsumRest hih ⊢
    grind

/-- Collect unique `R`-halves from a list of queries. -/
private def uniqueR {n : Nat} : List (BitVec n × BitVec n) → List (BitVec n)
  | [] => []
  | p :: rest =>
    let rs := uniqueR rest
    if p.2 ∈ rs then rs else p.2 :: rs

private theorem uniqueR_nodup {n : Nat} (qs : List (BitVec n × BitVec n)) :
    (uniqueR qs).Nodup := by
  induction qs with
  | nil => simp [uniqueR]
  | cons p rest ih =>
    simp only [uniqueR]
    split
    · exact ih
    · next hnot => exact List.nodup_cons.mpr ⟨hnot, ih⟩

private theorem mem_uniqueR {n : Nat} (qs : List (BitVec n × BitVec n)) :
    ∀ p ∈ qs, p.2 ∈ uniqueR qs := by
  induction qs with
  | nil => intro _ hp; cases hp
  | cons a rest ih =>
    intro p hp
    simp only [uniqueR]
    rcases List.mem_cons.mp hp with rfl | hrest
    · split
      · next hm => exact hm
      · simp
    · split
      · exact ih p hrest
      · simp [ih p hrest]

/-- **Core Bad-Event Bound for 3-Round Luby–Rackoff**:
In `feistelBadCoupling.runJointLeft`, for any `q`-query adversary `D`,
`Pr[bad] ≤ (q * (q - 1)) / 2^n`!
We prove this cleanly by factoring `runJointLeft` into:
1. Running `D` against pure `RF_{2n}` (producing a query log `cache` of length `≤ q` with `Nodup` keys),
2. Checking `!(cache.map (·.2.1)).Nodup` (bounded by `q(q-1)/(2·2^n)` via step-by-step induction) PLUS
   `hasS1Collision t₁ (cache.map Prod.fst)` over an independent `rf1OnKeys (uniqueR qs)` (bounded by `q(q-1)/(2·2^n)` via `rf1OnKeys_hasS1Collision_le`)! -/
private def hasS2Collision {n : Nat} : List (BitVec n) → Bool
  | [] => false
  | s :: rest => decide (s ∈ rest) || hasS2Collision rest

private def hasS1Fn {n : Nat} (f₁ : BitVec n → BitVec n) : List (BitVec n × BitVec n) → Bool
  | [] => false
  | p :: rest => rest.any (fun q => decide (p.1 ^^^ f₁ p.2 = q.1 ^^^ f₁ q.2)) || hasS1Fn f₁ rest

private theorem list_nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: tl, hnd => by
    rcases List.nodup_cons.mp hnd with ⟨haNot, hndTl⟩
    simp only [List.filter_cons]
    split
    · exact List.nodup_cons.mpr ⟨fun hm => haNot (List.mem_filter.mp hm).1, list_nodup_filter p hndTl⟩
    · exact list_nodup_filter p hndTl

private def feistelRemaining {n : Nat} (t₁ : RFTable (BitVec n) (BitVec n)) : List (BitVec n) :=
  (allSampleElems (BitVec n)).filter (fun r => (RFTable.lookup t₁ r).isNone)

private def completeRF1 {n : Nat} (t₁ : RFTable (BitVec n) (BitVec n)) :
    Dist (RFTable (BitVec n) (BitVec n)) :=
  (rf1OnKeys (feistelRemaining t₁)).map (fun ext => t₁ ++ ext)

private def rfTableToFn {n : Nat} (t : RFTable (BitVec n) (BitVec n)) : BitVec n → BitVec n :=
  fun r => (RFTable.lookup t r).getD 0

private theorem rfTable_lookup_append {n : Nat} (a b : RFTable (BitVec n) (BitVec n)) (r : BitVec n) :
    RFTable.lookup (a ++ b) r =
      match RFTable.lookup a r with
      | some y => some y
      | none   => RFTable.lookup b r := by
  induction a with
  | nil => rfl
  | cons kv tl ih =>
    simp only [List.cons_append, RFTable.lookup]
    by_cases h : r = kv.1
    · simp [h]
    · simp [h, ih]

private theorem mem_allSampleElems {n : Nat} (r : BitVec n) : r ∈ allSampleElems (BitVec n) := by
  dsimp only [allSampleElems]
  exact List.mem_map.mpr ⟨ComputableSample.encode r, List.mem_finRange _, ComputableSample.right_inv r⟩

/-- Key lazy-completion equivalence: evaluating one step of `rfStep r t₁` and then completing `t₁'`
yields the exact same `(y₁, fullFn)` distribution as completing `t₁` first and reading `fullFn r`. -/
private theorem feistel_rfStep_complete {n : Nat} (r : BitVec n) (t₁ : RFTable (BitVec n) (BitVec n)) :
    ((rfStep r t₁).bind fun (y₁, t₁') => (completeRF1 t₁').map fun full => (y₁, rfTableToFn full)) =
    (completeRF1 t₁).map (fun full => (rfTableToFn full r, rfTableToFn full)) := by
  dsimp only [rfStep, completeRF1]
  cases hlk : RFTable.lookup t₁ r with
  | some y₁ =>
    simp only [Dist.pure_bind, Dist.map_map]
    apply congrArg (fun g => (rf1OnKeys (feistelRemaining t₁)).map g)
    funext ext
    simp only [rfTableToFn, rfTable_lookup_append, hlk, Option.getD_some]
  | none =>
    have hrIn : r ∈ feistelRemaining t₁ := List.mem_filter.mpr ⟨mem_allSampleElems r, by simp [hlk]⟩
    have hndRem : (feistelRemaining t₁).Nodup := list_nodup_filter _ (allSampleElems_nodup (BitVec n))
    have hrf1_remove : ∀ (l : List (BitVec n)), l.Nodup → r ∈ l →
        ((Dist.uniformBitVec n).bind fun y₁ =>
          (rf1OnKeys (l.filter (fun x => decide (x ≠ r)))).map fun ext =>
            (y₁, fun x => if x = r then y₁ else (RFTable.lookup ext x).getD 0)) =
        (rf1OnKeys l).map (fun ext => ((RFTable.lookup ext r).getD 0, fun x => (RFTable.lookup ext x).getD 0)) := by
      intro l
      induction l with
      | nil => intro _ hr; cases hr
      | cons a tl ihl =>
        intro hndL hrin
        rcases List.nodup_cons.mp hndL with ⟨haNot, hndTl⟩
        by_cases har : a = r
        · subst har
          have hfilt : (a :: tl).filter (fun x => decide (x ≠ a)) = tl := by
            simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [List.filter_eq_self]
            intro x hx
            simp only [decide_eq_true_eq]
            intro hxa; subst hxa; exact haNot hx
          rw [hfilt]
          simp only [rf1OnKeys, Dist.map_bind, Dist.map_map]
          apply congrArg (Dist.bind (Dist.uniformBitVec n))
          funext y₁
          apply congrArg (fun g => (rf1OnKeys tl).map g)
          funext ext
          simp only [RFTable.lookup, ↓reduceIte, Option.getD_some]
          congr 1; funext x
          by_cases hx : x = a <;> simp [hx]
        · have hrTl : r ∈ tl := by
            rcases List.mem_cons.mp hrin with rfl | hm
            · exact False.elim (har rfl)
            · exact hm
          have hfilt : (a :: tl).filter (fun x => decide (x ≠ r)) =
              a :: tl.filter (fun x => decide (x ≠ r)) := by
            simp [har]
          rw [hfilt]
          simp only [rf1OnKeys, Dist.map_bind, Dist.map_map]
          have hcomm := Dist.bind_comm (Dist.uniformBitVec n) (Dist.uniformBitVec n)
            (fun y₁ ya => (rf1OnKeys (tl.filter (fun x => decide (x ≠ r)))).map fun ext =>
              (y₁, fun x => if x = r then y₁ else (RFTable.lookup ((a, ya) :: ext) x).getD 0))
          rw [hcomm]
          apply congrArg (Dist.bind (Dist.uniformBitVec n))
          funext ya
          have hstep := congrArg (Dist.map (fun (p : BitVec n × (BitVec n → BitVec n)) =>
            (p.1, fun x => if x = a then ya else p.2 x))) (ihl hndTl hrTl)
          simp only [Dist.map_bind, Dist.map_map] at hstep
          have hL : (fun y₁ => (rf1OnKeys (tl.filter (fun x => decide (x ≠ r)))).map fun ext =>
              (y₁, fun x => if x = r then y₁ else (RFTable.lookup ((a, ya) :: ext) x).getD 0)) =
              (fun y₁ => (rf1OnKeys (tl.filter (fun x => decide (x ≠ r)))).map fun ext =>
                (y₁, fun x => if x = a then ya else if x = r then y₁ else (RFTable.lookup ext x).getD 0)) := by
            funext y₁; apply congrArg (fun g => (rf1OnKeys _).map g); funext ext
            congr 1; funext x
            by_cases hxr : x = r
            · have hne' : r ≠ a := fun h => har h.symm
              simp [hxr, hne']
            · by_cases hxa : x = a
              · simp [hxa, har, RFTable.lookup]
              · simp [hxr, hxa, RFTable.lookup]
          have hR : (fun ext : RFTable (BitVec n) (BitVec n) =>
              ((RFTable.lookup ((a, ya) :: ext) r).getD 0, fun x => (RFTable.lookup ((a, ya) :: ext) x).getD 0)) =
              (fun ext => ((RFTable.lookup ext r).getD 0, fun x => if x = a then ya else (RFTable.lookup ext x).getD 0)) := by
            funext ext
            have hne' : r ≠ a := fun h => har h.symm
            simp only [RFTable.lookup, hne', ↓reduceIte]
            congr 1; funext x
            by_cases hxa : x = a <;> simp [hxa]
          rw [hL, hR]
          exact hstep
    have hremEq : ∀ y₁ : BitVec n, feistelRemaining ((r, y₁) :: t₁) =
        (feistelRemaining t₁).filter (fun x => decide (x ≠ r)) := by
      intro y₁
      dsimp only [feistelRemaining]
      rw [List.filter_filter]
      congr 1; funext x
      by_cases hxr : x = r
      · subst hxr; simp [RFTable.lookup]
      · simp [RFTable.lookup, hxr]
    simp only [Dist.bind_map, Dist.map_map, hremEq]
    have hlift := congrArg (Dist.map (fun (p : BitVec n × (BitVec n → BitVec n)) =>
      (p.1, fun x => match RFTable.lookup t₁ x with | some v => v | none => p.2 x)))
      (hrf1_remove (feistelRemaining t₁) hndRem hrIn)
    simp only [Dist.map_bind, Dist.map_map] at hlift
    have hL2 : (fun y₁ => (rf1OnKeys ((feistelRemaining t₁).filter (fun x => decide (x ≠ r)))).map fun ext =>
        (y₁, rfTableToFn (((r, y₁) :: t₁) ++ ext))) =
        (fun y₁ => (rf1OnKeys ((feistelRemaining t₁).filter (fun x => decide (x ≠ r)))).map fun ext =>
          (y₁, fun x => match RFTable.lookup t₁ x with
            | some v => v
            | none => if x = r then y₁ else (RFTable.lookup ext x).getD 0)) := by
      funext y₁; apply congrArg (fun g => (rf1OnKeys _).map g); funext ext
      congr 1; funext x
      simp only [rfTableToFn, List.cons_append, RFTable.lookup, rfTable_lookup_append]
      by_cases hxr : x = r
      · subst hxr; simp [hlk]
      · simp only [hxr, ↓reduceIte]
        cases RFTable.lookup t₁ x <;> rfl
    have hR2 : (fun ext : RFTable (BitVec n) (BitVec n) =>
        (rfTableToFn (t₁ ++ ext) r, rfTableToFn (t₁ ++ ext))) =
        (fun ext => ((RFTable.lookup ext r).getD 0,
          fun x => match RFTable.lookup t₁ x with | some v => v | none => (RFTable.lookup ext x).getD 0)) := by
      funext ext
      simp only [rfTableToFn, rfTable_lookup_append, hlk]
      congr 1; funext x
      simp only [rfTableToFn, rfTable_lookup_append]
      cases RFTable.lookup t₁ x <;> rfl
    rw [hL2, hR2]
    exact hlift

private theorem hasS1Fn_eq_hasS1Collision {n : Nat}
    (t : RFTable (BitVec n) (BitVec n)) (qs : List (BitVec n × BitVec n)) :
    hasS1Fn (rfTableToFn t) qs = hasS1Collision t qs := by
  induction qs with
  | nil => rfl
  | cons a tl ih => simp only [hasS1Fn, hasS1Collision, ih, rfTableToFn]; rfl

private theorem feistel_rf2n_suffix {n : Nat}
    (c' : AdversaryComp Op (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool)
    (tbl : RFTable (BitVec n × BitVec n) (BitVec n × BitVec n))
    (P : RFTable (BitVec n × BitVec n) (BitVec n × BitVec n) → Bool)
    (hstepP : ∀ x y t, P t = true → P ((x, y) :: t) = true)
    (hP : P tbl = true) :
    (OracleReduction.evalAdversaryState evalOp
      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries c' tbl).expect
      (fun r => if P r.2 then (0 : Rat) else 1) = 0 := by
  induction c' generalizing tbl with
  | pure b => simp [OracleReduction.evalAdversaryState, hP]
  | call ii kk ihk =>
    cases ii with
    | rand rd =>
      simp only [OracleReduction.evalAdversaryState, Dist.expect_bind]
      have h0 : (fun x => (OracleReduction.evalAdversaryState evalOp
          (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
          (kk x) tbl).expect (fun r => if P r.2 then (0 : Rat) else 1)) = (fun _ => (0 : Rat)) := by
        funext x; exact ihk x tbl hP
      exact Eq.trans (congrArg (Dist.expect (RandSpec.toDist rd)) h0) (Dist.expect_const _ 0)
    | op opP => exact ihk (evalOp opP) tbl hP
    | oracle q =>
      simp only [OracleReduction.evalAdversaryState, PRF.randomFunctionOracle, Dist.expect_bind]
      cases RFTable.lookup tbl q with
      | some y => simp only [Dist.expect_pure]; exact ihk y tbl hP
      | none =>
        simp only [Dist.expect_map]
        have h0 : (fun y => (OracleReduction.evalAdversaryState evalOp
            (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
            (kk y) ((q, y) :: tbl)).expect (fun r => if P r.2 then (0 : Rat) else 1)) = (fun _ => (0 : Rat)) := by
          funext y; exact ihk y ((q, y) :: tbl) (hstepP q y tbl hP)
        exact Eq.trans (congrArg (Dist.expect _) h0) (Dist.expect_const _ 0)

/-- Coupling `feistelBadCoupling.runJointLeft` against pure `RF_{2n}` + independent `completeRF1`. -/
private theorem feistel_runJointLeft_le {n : Nat}
    (c : AdversaryComp Op (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool)
    (st : FeistelJoint n) (hcons : st.bad = false → FeistelConsistent st) :
    ((feistelBadCoupling n).runJointLeft evalOp c st).expect (fun r => if r.2.bad then (1 : Rat) else 0) ≤
    ((completeRF1 st.t₁).map rfTableToFn).expect (fun f₁ =>
      (OracleReduction.evalAdversaryState evalOp
        (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries c st.cache).expect
        (fun r =>
          if st.bad || hasS1Fn f₁ (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
          then (1 : Rat) else 0)) := by
  let toFn := @rfTableToFn n
  have hrfStep_complete := @feistel_rfStep_complete n
  have hlookup_append := @rfTable_lookup_append n
  have hdomEq : ∀ (st : FeistelJoint n), FeistelConsistent st →
      ∀ (full : RFTable (BitVec n) (BitVec n)),
        (∀ r y, RFTable.lookup st.t₁ r = some y → toFn full r = y) →
        st.bad = false →
        ∀ (p : BitVec n × BitVec n),
          (RFTable.lookup st.t₂ (p.1 ^^^ toFn full p.2)).isSome = true →
          (st.cache.map Prod.fst).any (fun q => decide (p.1 ^^^ toFn full p.2 = q.1 ^^^ toFn full q.2)) = true := by
    intro st hcons full hfull _ p hsome
    rcases hcons.2.2.1 _ hsome with ⟨entry, hentry, y₁, hy₁, heq⟩
    rw [List.any_eq_true]
    refine ⟨entry.1, List.mem_map.mpr ⟨entry, hentry, rfl⟩, ?_⟩
    rw [hfull entry.1.2 y₁ hy₁]
    simp [heq]
  have hs2Eq : ∀ (st : FeistelJoint n), FeistelConsistent st →
      ∀ (s₂ : BitVec n),
        (RFTable.lookup st.t₃ s₂).isSome = true →
        s₂ ∈ st.cache.map (fun e => e.2.1) := by
    intro st hcons s₂ hsome
    rcases hcons.2.2.2 s₂ hsome with ⟨entry, hentry, heq⟩
    exact List.mem_map.mpr ⟨entry, hentry, heq⟩
  revert st hcons
  induction c with
    | pure b =>
      intro st _
      simp only [BadEventCoupling.runJointLeft, OracleReduction.evalAdversaryState,
        Dist.expect_pure, Dist.expect_map]
      rw [← Dist.expect_const (completeRF1 st.t₁) (if st.bad then (1 : Rat) else 0)]
      apply Dist.expect_mono
      intro full
      cases st.bad <;> simp <;> split <;> grind
    | call i cont ih =>
      intro st hcons
      cases i with
      | rand rd =>
        simp only [BadEventCoupling.runJointLeft, OracleReduction.evalAdversaryState,
          Dist.expect_bind, Dist.expect_map]
        have hswap := Dist.expect_bind_comm (RandSpec.toDist rd) (completeRF1 st.t₁)
          (fun x full =>
            (OracleReduction.evalAdversaryState evalOp
              (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries (cont x) st.cache).expect
              (fun r =>
                if st.bad || hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                then (1 : Rat) else 0))
        rw [← hswap]
        apply Dist.expect_mono
        intro x
        have hx := ih x st hcons
        simpa [Dist.expect_map] using hx
      | op opP => exact ih (evalOp opP) st hcons
      | oracle p =>
        cases hsb : st.bad with
        | true =>
          -- Already `bad = true`: LHS ≤ 1 and RHS = 1!
          have hL : ((feistelBadCoupling n).runJointLeft evalOp (.call (.oracle p) cont) st).expect
              (fun r => if r.2.bad then (1 : Rat) else 0) ≤ 1 := by
            conv => rhs; rw [← Dist.expect_const ((feistelBadCoupling n).runJointLeft evalOp (.call (.oracle p) cont) st) (1 : Rat)]
            exact Dist.expect_mono _ _ _ (fun r => by
              cases r.2.bad
              · exact (by decide : (0 : Rat) ≤ 1)
              · exact Rat.le_refl)
          have hR : (((completeRF1 st.t₁).map toFn).expect fun f₁ =>
              (OracleReduction.evalAdversaryState evalOp
                (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                (.call (.oracle p) cont) st.cache).expect
                (fun r => if true || hasS1Fn f₁ (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                  then (1 : Rat) else 0)) = 1 := by
            simp only [Bool.true_or, ↓reduceIte, Dist.expect_const]
          have h1R : (1 : Rat) ≤ (((completeRF1 st.t₁).map toFn).expect fun f₁ =>
              (OracleReduction.evalAdversaryState evalOp
                (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                (.call (.oracle p) cont) st.cache).expect
                (fun r => if true || hasS1Fn f₁ (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                  then (1 : Rat) else 0)) := by
            rw [hR]; exact Rat.le_refl
          exact Rat.le_trans hL h1R
        | false =>
          have hC := hcons hsb
          cases hlk : RFTable.lookup st.cache p with
          | some out =>
            -- Repeat query when `bad = false` and `FeistelConsistent st`: `feistelHybrid3` returns `out` deterministically!
            rcases hC.1 p out hlk with ⟨y₁, y₂, y₃, hy₁, hy₂, hs₂, hy₃, hs₃⟩
            have hdet : (feistelHybrid3 n).queries p (st.t₁, st.t₂, st.t₃) =
                Dist.pure (out, (st.t₁, st.t₂, st.t₃)) := by
              simp only [feistelHybrid3, rfStep, hy₁, Dist.pure_bind, hy₂, ← hs₂, hy₃, Dist.map_pure]
              rcases out with ⟨o1, o2⟩
              have ho2 : p.1 ^^^ y₁ ^^^ y₃ = o2 := hs₃.symm
              rw [ho2]
            have hstEq : ({ cache := st.cache, t₁ := st.t₁, t₂ := st.t₂, t₃ := st.t₃, bad := decide ¬out = out } : FeistelJoint n) = st := by
              cases st; simp_all
            have hLHS : ((feistelBadCoupling n).runJointLeft evalOp (.call (.oracle p) cont) st) =
                ((feistelBadCoupling n).runJointLeft evalOp (cont out) st) := by
              change ((feistelJointStep p st).bind fun t => (feistelBadCoupling n).runJointLeft evalOp (cont t.1) t.2.2) = _
              unfold feistelJointStep
              rw [hlk]
              simp only [hsb, Bool.false_eq_true, ↓reduceIte, hdet]
              change (Dist.pure (out, out, ({ cache := st.cache, t₁ := st.t₁, t₂ := st.t₂, t₃ := st.t₃, bad := decide ¬out = out } : FeistelJoint n))).bind
                  (fun t => (feistelBadCoupling n).runJointLeft evalOp (cont t.1) t.2.2) = _
              rw [hstEq, Dist.pure_bind]
            have hRHS : (OracleReduction.evalAdversaryState evalOp
                (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                (.call (.oracle p) cont) st.cache) =
                (OracleReduction.evalAdversaryState evalOp
                (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                (cont out) st.cache) := by
              simp only [OracleReduction.evalAdversaryState, PRF.randomFunctionOracle, hlk, Dist.pure_bind]
            rw [hLHS, hRHS]
            have hihOut := ih out st hcons
            simpa only [hsb] using hihOut
          | none =>
            -- Fresh query `(L, R)` when `bad = false`!
            simp only [BadEventCoupling.runJointLeft, feistelBadCoupling, feistelJointStep,
              OracleReduction.evalAdversaryState, PRF.randomFunctionOracle, hlk,
              Dist.expect_bind, Dist.expect_map, hsb, Bool.false_or]
            -- Apply IH to each `(y₁, t₁', s₂_clean, s₃_clean)` branch!
            have hstepIH : ∀ (r₁ : BitVec n × RFTable (BitVec n) (BitVec n)) (s₂_clean s₃_clean : BitVec n),
                (RFTable.lookup st.t₁ p.2 = some r₁.1 ∧ r₁.2 = st.t₁ ∨
                 RFTable.lookup st.t₁ p.2 = none ∧ r₁.2 = (p.2, r₁.1) :: st.t₁) →
                let s₁ := p.1 ^^^ r₁.1
                let (s₂_real, t₂', hit₂) :=
                  match RFTable.lookup st.t₂ s₁ with
                  | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                  | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
                let (s₃_real, t₃', hit₃) :=
                  match RFTable.lookup st.t₃ s₂_real with
                  | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                  | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
                let st' : FeistelJoint n :=
                  { cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                    t₁ := r₁.2, t₂ := t₂', t₃ := t₃', bad := hit₂ || hit₃ }
                ((feistelBadCoupling n).runJointLeft evalOp (cont (s₂_clean, s₃_clean)) st').expect
                  (fun r => if r.2.bad then (1 : Rat) else 0) ≤
                ((completeRF1 r₁.2).map toFn).expect (fun f₁ =>
                  (OracleReduction.evalAdversaryState evalOp
                    (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                    (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                    (fun r =>
                      if hasS1Fn f₁ (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                      then (1 : Rat) else 0)) := by
              intro r₁ s₂_clean s₃_clean hr₁
              dsimp only
              let s₁ := p.1 ^^^ r₁.1
              let st₂p := match RFTable.lookup st.t₂ s₁ with
                | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
              let st₃p := match RFTable.lookup st.t₃ st₂p.1 with
                | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                | none    => (s₃_clean, (st₂p.1, s₁ ^^^ s₃_clean) :: st.t₃, false)
              let st' : FeistelJoint n :=
                { cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                  t₁ := r₁.2, t₂ := st₂p.2.1, t₃ := st₃p.2.1, bad := st₂p.2.2 || st₃p.2.2 }
              -- First apply IH on `st'` (checking `st'.bad = false → FeistelConsistent st'`)!
              have hcons' : st'.bad = false → FeistelConsistent st' := by
                intro hclean'
                dsimp only [st', st₂p, st₃p] at hclean' ⊢
                cases h₂ : RFTable.lookup st.t₂ s₁ with
                | some _ => simp [h₂] at hclean'
                | none =>
                  simp only [h₂, Bool.false_or] at hclean'
                  cases h₃ : RFTable.lookup st.t₃ s₂_clean with
                  | some _ => simp [h₃] at hclean'
                  | none =>
                    have ht₁_ext : ∀ rx yx, RFTable.lookup st.t₁ rx = some yx → RFTable.lookup r₁.2 rx = some yx := by
                      intro rx yx hrx
                      rcases hr₁ with ⟨_, heq⟩ | ⟨hnone, heq⟩
                      · rw [heq]; exact hrx
                      · rw [heq]; exact rfTable_lookup_cons_of_none hnone hrx
                    have ht₁_p : RFTable.lookup r₁.2 p.2 = some r₁.1 := by
                      rcases hr₁ with ⟨hsm, heq⟩ | ⟨_, heq⟩
                      · rw [heq]; exact hsm
                      · rw [heq]; simp [RFTable.lookup]
                    refine ⟨?_, ?_, ?_, ?_⟩
                    · intro q out hq
                      simp only [RFTable.lookup] at hq
                      by_cases hqp : q = p
                      · rw [hqp] at hq ⊢
                        simp only [↓reduceIte, Option.some.injEq] at hq
                        rw [← hq]
                        refine ⟨r₁.1, p.2 ^^^ s₂_clean, s₁ ^^^ s₃_clean, ht₁_p, ?_, ?_, ?_, ?_⟩
                        · simp [RFTable.lookup, s₁]
                        · rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
                        · simp [RFTable.lookup]
                        · dsimp only [s₁]; rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
                      · simp only [hqp, ↓reduceIte] at hq
                        rcases hC.1 q out hq with ⟨y₁, y₂, y₃, hy₁, hy₂, hs₂, hy₃, hs₃⟩
                        exact ⟨y₁, y₂, y₃, ht₁_ext _ _ hy₁,
                          rfTable_lookup_cons_of_none h₂ hy₂, hs₂,
                          rfTable_lookup_cons_of_none h₃ hy₃, hs₃⟩
                    · intro rx hrx
                      rcases hr₁ with ⟨_, heq⟩ | ⟨_, heq⟩
                      · rw [heq] at hrx
                        rcases hC.2.1 rx hrx with ⟨e, he, heq'⟩; exact ⟨e, by simp [he], heq'⟩
                      · rw [heq] at hrx
                        simp only [RFTable.lookup] at hrx
                        by_cases hx : rx = p.2
                        · exact ⟨(p, (s₂_clean, s₃_clean)), by simp, hx.symm⟩
                        · simp only [hx, ↓reduceIte] at hrx
                          rcases hC.2.1 rx hrx with ⟨e, he, heq'⟩; exact ⟨e, by simp [he], heq'⟩
                    · intro sx hsx
                      simp only [RFTable.lookup] at hsx
                      by_cases hx : sx = s₁
                      · exact ⟨(p, (s₂_clean, s₃_clean)), by simp, r₁.1, ht₁_p, hx.symm⟩
                      · simp only [hx, ↓reduceIte] at hsx
                        rcases hC.2.2.1 sx hsx with ⟨e, he, y₁, hy₁, heq⟩
                        exact ⟨e, by simp [he], y₁, ht₁_ext _ _ hy₁, heq⟩
                    · intro sx hsx
                      simp only [RFTable.lookup] at hsx
                      by_cases hx : sx = s₂_clean
                      · exact ⟨(p, (s₂_clean, s₃_clean)), by simp, hx.symm⟩
                      · simp only [hx, ↓reduceIte] at hsx
                        rcases hC.2.2.2 sx hsx with ⟨e, he, heq⟩
                        exact ⟨e, by simp [he], heq⟩
              have hih' := ih (s₂_clean, s₃_clean) st' hcons'
              -- Now show that for every `full` in the support of `completeRF1 r₁.2` and every `r` in the
              -- support of `evalAdversaryState RF_{2n} ... ((p, (s₂_clean, s₃_clean)) :: st.cache)`,
              -- `st'.bad = true` ALREADY implies `hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (·.2.1)) = true`!
              -- Because `cache` only grows by prepending (so `(p, (s₂_clean, s₃_clean)) :: st.cache` is a suffix of `r.2`!),
              -- and `hasS1Fn` / `hasS2Collision` are monotone under prepending!
              have hmono_s1 : ∀ (f₁ : BitVec n → BitVec n) (a : BitVec n × BitVec n) (l : List (BitVec n × BitVec n)),
                  hasS1Fn f₁ l = true → hasS1Fn f₁ (a :: l) = true := by
                intro f₁ a l hl; change (_ || hasS1Fn f₁ l) = true; simp [hl]
              have hmono_s2 : ∀ (a : BitVec n) (l : List (BitVec n)),
                  hasS2Collision l = true → hasS2Collision (a :: l) = true := by
                intro a l hl; simp [hasS2Collision, hl]
              refine Rat.le_trans hih' ?_
              dsimp only [completeRF1]
              simp only [Dist.expect_map]
              apply Dist.expect_mono
              intro ext
              let full := r₁.2 ++ ext
              have hfull_st : ∀ rx yx, RFTable.lookup st.t₁ rx = some yx → toFn full rx = yx := by
                intro rx yx hrx
                have hrx' : RFTable.lookup r₁.2 rx = some yx := by
                  rcases hr₁ with ⟨_, heq⟩ | ⟨hnone, heq⟩
                  · rw [heq]; exact hrx
                  · rw [heq]; exact rfTable_lookup_cons_of_none hnone hrx
                simp [toFn, rfTableToFn, full, hlookup_append, hrx']
              have hfull_p : toFn full p.2 = r₁.1 := by
                have hp' : RFTable.lookup r₁.2 p.2 = some r₁.1 := by
                  rcases hr₁ with ⟨hsm, heq⟩ | ⟨_, heq⟩
                  · rw [heq]; exact hsm
                  · rw [heq]; simp [RFTable.lookup]
                simp [toFn, rfTableToFn, full, hlookup_append, hp']
              cases hstb' : st'.bad with
              | false =>
                simp only [Bool.false_or]
                exact Rat.le_refl
              | true =>
                have hbaseTrue : hasS1Fn (toFn full) (((p, (s₂_clean, s₃_clean)) :: st.cache).map Prod.fst) ||
                    hasS2Collision (((p, (s₂_clean, s₃_clean)) :: st.cache).map (fun e => e.2.1)) = true := by
                  dsimp only [st', st₂p, st₃p] at hstb'
                  cases h₂ : RFTable.lookup st.t₂ s₁ with
                  | some y₂ =>
                    have hsome₂ : (RFTable.lookup st.t₂ (p.1 ^^^ toFn full p.2)).isSome = true := by
                      rw [hfull_p]; simp [s₁, h₂]
                    have hany := hdomEq st hC full hfull_st hsb p hsome₂
                    have hs1T : hasS1Fn (toFn full) (((p, (s₂_clean, s₃_clean)) :: st.cache).map Prod.fst) = true := by
                      change ((st.cache.map Prod.fst).any (fun q => decide (p.1 ^^^ toFn full p.2 = q.1 ^^^ toFn full q.2)) || _) = true
                      rw [hany]; rfl
                    rw [hs1T]; rfl
                  | none =>
                    simp only [h₂, Bool.false_or] at hstb'
                    cases h₃ : RFTable.lookup st.t₃ s₂_clean with
                    | none => simp [h₃] at hstb'
                    | some y₃ =>
                      have hmem := hs2Eq st hC s₂_clean (by simp [h₃])
                      have hs2T : hasS2Collision (((p, (s₂_clean, s₃_clean)) :: st.cache).map (fun e => e.2.1)) = true := by
                        simp [hasS2Collision, hmem]
                      rw [hs2T]; exact Bool.or_true _
                let P : RFTable (BitVec n × BitVec n) (BitVec n × BitVec n) → Bool := fun tbl =>
                  hasS1Fn (toFn full) (tbl.map Prod.fst) || hasS2Collision (tbl.map (fun e => e.2.1))
                have hPstep : ∀ x y t, P t = true → P ((x, y) :: t) = true := by
                  intro x y t ht
                  dsimp only [P] at ht ⊢
                  rcases Bool.or_eq_true_iff.mp ht with h1 | h2
                  · simp [hmono_s1 _ x _ h1]
                  · simp [hmono_s2 y.1 _ h2]
                have hzero := feistel_rf2n_suffix (evalOp := evalOp)
                  (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache) P hPstep hbaseTrue
                simp only [Bool.true_or, ↓reduceIte]
                have hdiff : (OracleReduction.evalAdversaryState evalOp
                    (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                    (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                    (fun r => (1 : Rat) - (if P r.2 then (1 : Rat) else 0)) = 0 := by
                  have hfn : (fun r : Bool × RFTable (BitVec n × BitVec n) (BitVec n × BitVec n) =>
                      (1 : Rat) - (if P r.2 then (1 : Rat) else 0)) =
                      (fun r => if P r.2 then (0 : Rat) else 1) := by
                    funext r
                    by_cases hp : P r.2 = true
                    · simp only [hp, ↓reduceIte]; grind
                    · simp only [Bool.eq_false_iff.mpr hp, Bool.false_eq_true, ↓reduceIte]; grind
                  exact Eq.trans (congrArg (Dist.expect _) hfn) hzero
                rw [Dist.expect_sub, Dist.expect_const] at hdiff
                rw [Dist.expect_const]
                have h1eq : (1 : Rat) = (OracleReduction.evalAdversaryState evalOp
                    (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                    (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                    (fun r => if P r.2 then (1 : Rat) else 0) := by
                  have hsub : ∀ a b : Rat, a - b = 0 → a = b := fun a b hab => by grind
                  exact hsub _ _ hdiff
                have hleOfEq : ∀ a b : Rat, a = b → a ≤ b := fun _ _ h => h ▸ Rat.le_refl
                exact hleOfEq _ _ h1eq
            -- Now combine `hstepIH` with `hrfStep_complete` and `Dist.bind_comm`!
            have hstep1 : (rfStep p.2 st.t₁).expect (fun r₁ =>
                (Dist.uniformBitVec n).expect fun s₂_clean =>
                (Dist.uniformBitVec n).expect fun s₃_clean =>
                  let s₁ := p.1 ^^^ r₁.1
                  let (s₂_real, t₂', hit₂) :=
                    match RFTable.lookup st.t₂ s₁ with
                    | some y₂ => (p.2 ^^^ y₂, st.t₂, true)
                    | none    => (s₂_clean, (s₁, p.2 ^^^ s₂_clean) :: st.t₂, false)
                  let (s₃_real, t₃', hit₃) :=
                    match RFTable.lookup st.t₃ s₂_real with
                    | some y₃ => (s₁ ^^^ y₃, st.t₃, true)
                    | none    => (s₃_clean, (s₂_real, s₁ ^^^ s₃_clean) :: st.t₃, false)
                  ((feistelBadCoupling n).runJointLeft evalOp (cont (s₂_clean, s₃_clean))
                    { cache := (p, (s₂_clean, s₃_clean)) :: st.cache
                      t₁ := r₁.2, t₂ := t₂', t₃ := t₃', bad := hit₂ || hit₃ }).expect
                    (fun r => if r.2.bad then (1 : Rat) else 0)) ≤
                ((rfStep p.2 st.t₁).bind fun r₁ => (completeRF1 r₁.2).map fun full => (r₁.1, toFn full)).expect
                  (fun rf =>
                    (Dist.uniformBitVec n).expect fun s₂_clean =>
                    (Dist.uniformBitVec n).expect fun s₃_clean =>
                      (OracleReduction.evalAdversaryState evalOp
                        (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                        (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                        (fun r =>
                          if hasS1Fn rf.2 (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                          then (1 : Rat) else 0)) := by
              rw [Dist.expect_bind]
              -- Use `rfStep` case split so `hr₁` holds for every point in support!
              dsimp only [rfStep]
              cases hlk1 : RFTable.lookup st.t₁ p.2 with
              | some y₁ =>
                simp only [Dist.expect_pure, Dist.expect_map]
                have hsw := Dist.expect_bind_comm (Dist.uniformBitVec n) (completeRF1 st.t₁)
                  (fun s₂_clean full =>
                    (Dist.uniformBitVec n).expect fun s₃_clean =>
                      (OracleReduction.evalAdversaryState evalOp
                        (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                        (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                        (fun r =>
                          if hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                          then (1 : Rat) else 0))
                rw [← hsw]
                apply Dist.expect_mono; intro s₂_clean
                have hsw2 := Dist.expect_bind_comm (Dist.uniformBitVec n) (completeRF1 st.t₁)
                  (fun s₃_clean full =>
                    (OracleReduction.evalAdversaryState evalOp
                      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                      (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                      (fun r =>
                        if hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                        then (1 : Rat) else 0))
                rw [← hsw2]
                apply Dist.expect_mono; intro s₃_clean
                have h := hstepIH (y₁, st.t₁) s₂_clean s₃_clean (Or.inl ⟨hlk1, rfl⟩)
                simpa [Dist.expect_map] using h
              | none =>
                simp only [Dist.expect_map]
                apply Dist.expect_mono; intro y₁
                have hsw := Dist.expect_bind_comm (Dist.uniformBitVec n) (completeRF1 ((p.2, y₁) :: st.t₁))
                  (fun s₂_clean full =>
                    (Dist.uniformBitVec n).expect fun s₃_clean =>
                      (OracleReduction.evalAdversaryState evalOp
                        (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                        (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                        (fun r =>
                          if hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                          then (1 : Rat) else 0))
                rw [← hsw]
                apply Dist.expect_mono; intro s₂_clean
                have hsw2 := Dist.expect_bind_comm (Dist.uniformBitVec n) (completeRF1 ((p.2, y₁) :: st.t₁))
                  (fun s₃_clean full =>
                    (OracleReduction.evalAdversaryState evalOp
                      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                      (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                      (fun r =>
                        if hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                        then (1 : Rat) else 0))
                rw [← hsw2]
                apply Dist.expect_mono; intro s₃_clean
                have h := hstepIH (y₁, (p.2, y₁) :: st.t₁) s₂_clean s₃_clean (Or.inr ⟨hlk1, rfl⟩)
                simpa [Dist.expect_map] using h
            refine Rat.le_trans hstep1 ?_
            rw [hrfStep_complete p.2 st.t₁, Dist.expect_map]
            suffices hEq : (completeRF1 st.t₁).expect (fun full =>
                (Dist.uniformBitVec n).expect fun s₂_clean =>
                (Dist.uniformBitVec n).expect fun s₃_clean =>
                  (OracleReduction.evalAdversaryState evalOp
                    (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                    (cont (s₂_clean, s₃_clean)) ((p, (s₂_clean, s₃_clean)) :: st.cache)).expect
                    (fun r =>
                      if hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                      then (1 : Rat) else 0)) =
                (completeRF1 st.t₁).expect (fun full =>
                  ((ComputableSample.uniformDist (BitVec n × BitVec n)).map fun y =>
                    (y, (p, y) :: st.cache)).expect fun a =>
                    (OracleReduction.evalAdversaryState evalOp
                      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                      (cont a.1) a.2).expect fun r =>
                      if hasS1Fn (toFn full) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                      then (1 : Rat) else 0) by
              rw [hEq]; exact Rat.le_refl
            apply congrArg (Dist.expect (completeRF1 st.t₁))
            funext full
            rw [ComputableSample.uniformDist_prod, ComputableSample.uniformDist_bitVec,
              Dist.map_bind, Dist.expect_bind]
            apply congrArg (Dist.expect (Dist.uniformBitVec n))
            funext s₂_clean
            rw [Dist.map_map, Dist.expect_map]

/-- Bounding the combined `s₁`-collision + `s₂`-collision event over `m` queries to pure `RF_{2n}`. -/
private theorem feistel_rf2n_collision_le {n : Nat} (m k : Nat)
    (c : AdversaryComp Op (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool)
    (tbl : RFTable (BitVec n × BitVec n) (BitVec n × BitVec n))
    (hc : AdversaryQueryLe (.ofNat m) c) (hlen : tbl.length ≤ k) (hnd : (tbl.map Prod.fst).Nodup) :
    (OracleReduction.evalAdversaryState evalOp
      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries c tbl).expect
      (fun r => (rf1OnKeys (allSampleElems (BitVec n))).expect fun t₁ =>
        if hasS1Fn (rfTableToFn t₁) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
        then (1 : Rat) else 0) ≤
    (if hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) +
    sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) k m +
    ((((k + m) * (k + m - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat)) := by
  let allKeys := allSampleElems (BitVec n)
  have hAllNodup : allKeys.Nodup := allSampleElems_nodup (BitVec n)
  have hAllMem : ∀ r : BitVec n, r ∈ allKeys := mem_allSampleElems
  let toFn := @rfTableToFn n
  have hhasS1_eq := @hasS1Fn_eq_hasS1Collision n
  revert k c tbl hc hlen hnd
  induction m with
    | zero =>
      intro k c tbl hc hlen hnd
      induction c with
      | pure b =>
        simp only [OracleReduction.evalAdversaryState, Dist.expect_pure, sumStepErrFrom, Nat.add_zero]
        have hsplit : ∀ t₁ : RFTable (BitVec n) (BitVec n),
            (if hasS1Fn (toFn t₁) (tbl.map Prod.fst) || hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) ≤
            (if hasS1Collision t₁ (tbl.map Prod.fst) then (1 : Rat) else 0) +
            (if hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) := by
          intro t₁
          rw [hhasS1_eq]
          cases hasS1Collision t₁ (tbl.map Prod.fst) <;> cases hasS2Collision (tbl.map (fun e => e.2.1)) <;> simp <;> grind
        have hm := Dist.expect_mono (rf1OnKeys allKeys) _ _ hsplit
        rw [Dist.expect_add, Dist.expect_const] at hm
        have hs1 := rf1OnKeys_hasS1Collision_le allKeys hAllNodup (tbl.map Prod.fst) hnd (fun p _ => hAllMem p.2)
        unfold Dist.probEvent at hs1
        have hlenEq : (tbl.map Prod.fst).length = tbl.length := List.length_map _
        rw [hlenEq] at hs1
        have hnatLe : tbl.length * (tbl.length - 1) / 2 ≤ k * (k - 1) / 2 := by
          have h1 : tbl.length * (tbl.length - 1) ≤ k * (k - 1) :=
            Nat.mul_le_mul hlen (Nat.sub_le_sub_right hlen 1)
          omega
        have hinv : 0 ≤ (((2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg (2 ^ n))
        have hleR : ((tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) ≤ ((k * (k - 1) / 2 : Nat) : Rat) := by
          have hk : k * (k - 1) / 2 = tbl.length * (tbl.length - 1) / 2 + (k * (k - 1) / 2 - tbl.length * (tbl.length - 1) / 2) := by omega
          rw [hk]
          have hcast : ((tbl.length * (tbl.length - 1) / 2 + (k * (k - 1) / 2 - tbl.length * (tbl.length - 1) / 2) : Nat) : Rat) =
              ((tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) + ((k * (k - 1) / 2 - tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) := by grind
          rw [hcast]
          have hnn := rat_natCast_nonneg (k * (k - 1) / 2 - tbl.length * (tbl.length - 1) / 2)
          grind
        rw [Rat.div_def] at hs1 ⊢
        have hd := Rat.mul_nonneg (show 0 ≤ ((k * (k - 1) / 2 : Nat) : Rat) - ((tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) by grind) hinv
        grind
      | call ii kk ihk =>
        cases ii with
        | oracle _ => exact False.elim (Comp.QueryLe.no_call_zero rfl hc)
        | rand rd =>
          simp only [OracleReduction.evalAdversaryState, Dist.expect_bind]
          rw [← Dist.expect_const (RandSpec.toDist rd)
            ((if hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) +
             sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) k 0 +
             (((k + 0) * (k + 0 - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat))]
          exact Dist.expect_mono _ _ _ (fun x => ihk x (Comp.QueryLe.inv_call_false rfl hc x))
        | op opP => exact ihk (evalOp opP) (Comp.QueryLe.inv_call_false rfl hc (evalOp opP))
    | succ m ihm =>
      intro k c tbl hc hlen hnd
      induction c with
      | pure b =>
        simp only [OracleReduction.evalAdversaryState, Dist.expect_pure]
        have hsplit : ∀ t₁ : RFTable (BitVec n) (BitVec n),
            (if hasS1Fn (toFn t₁) (tbl.map Prod.fst) || hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) ≤
            (if hasS1Collision t₁ (tbl.map Prod.fst) then (1 : Rat) else 0) +
            (if hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) := by
          intro t₁; rw [hhasS1_eq]
          cases hasS1Collision t₁ (tbl.map Prod.fst) <;> cases hasS2Collision (tbl.map (fun e => e.2.1)) <;> simp <;> grind
        have hm := Dist.expect_mono (rf1OnKeys allKeys) _ _ hsplit
        rw [Dist.expect_add, Dist.expect_const] at hm
        have hs1 := rf1OnKeys_hasS1Collision_le allKeys hAllNodup (tbl.map Prod.fst) hnd (fun p _ => hAllMem p.2)
        unfold Dist.probEvent at hs1
        have hlenEq : (tbl.map Prod.fst).length = tbl.length := List.length_map _
        rw [hlenEq] at hs1
        have hnatLe : tbl.length * (tbl.length - 1) / 2 ≤ (k + (m + 1)) * (k + (m + 1) - 1) / 2 := by
          have h1 : tbl.length ≤ k + (m + 1) := by omega
          have h2 : tbl.length * (tbl.length - 1) ≤ (k + (m + 1)) * (k + (m + 1) - 1) :=
            Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1)
          omega
        have hinv : 0 ≤ (((2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg (2 ^ n))
        have hleR : ((tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) ≤
            (((k + (m + 1)) * (k + (m + 1) - 1) / 2 : Nat) : Rat) := by
          have hk : (k + (m + 1)) * (k + (m + 1) - 1) / 2 = tbl.length * (tbl.length - 1) / 2 +
              ((k + (m + 1)) * (k + (m + 1) - 1) / 2 - tbl.length * (tbl.length - 1) / 2) := by omega
          rw [hk]
          have hcast : ((tbl.length * (tbl.length - 1) / 2 + ((k + (m + 1)) * (k + (m + 1) - 1) / 2 - tbl.length * (tbl.length - 1) / 2) : Nat) : Rat) =
              ((tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) + (((k + (m + 1)) * (k + (m + 1) - 1) / 2 - tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) := by grind
          rw [hcast]
          have hnn := rat_natCast_nonneg ((k + (m + 1)) * (k + (m + 1) - 1) / 2 - tbl.length * (tbl.length - 1) / 2)
          grind
        have hnnSum := sumStepErrFrom_nonneg (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat))
          (fun j => rat_div_nonneg (rat_natCast_nonneg j) (rat_natCast_nonneg (2 ^ n))) k (m + 1)
        rw [Rat.div_def] at hs1 ⊢
        have hd := Rat.mul_nonneg (show 0 ≤ (((k + (m + 1)) * (k + (m + 1) - 1) / 2 : Nat) : Rat) - ((tbl.length * (tbl.length - 1) / 2 : Nat) : Rat) by grind) hinv
        grind
      | call ii kk ihk =>
        cases ii with
        | rand rd =>
          simp only [OracleReduction.evalAdversaryState, Dist.expect_bind]
          rw [← Dist.expect_const (RandSpec.toDist rd)
            ((if hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) +
             sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) k (m + 1) +
             (((k + (m + 1)) * (k + (m + 1) - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat))]
          exact Dist.expect_mono _ _ _ (fun x => ihk x (Comp.QueryLe.inv_call_false rfl hc x))
        | op opP => exact ihk (evalOp opP) (Comp.QueryLe.inv_call_false rfl hc (evalOp opP))
        | oracle p =>
          have hsub := Comp.QueryLe.inv_call_true rfl hc
          simp only [OracleReduction.evalAdversaryState, PRF.randomFunctionOracle, Dist.expect_bind]
          cases hlk : RFTable.lookup tbl p with
          | some y =>
            simp only [Dist.expect_pure]
            have hih' := ihm (k + 1) (kk y) tbl (hsub y) (by omega) hnd
            have hkm : k + 1 + m = k + (m + 1) := by omega
            rw [hkm] at hih'
            dsimp only [sumStepErrFrom]
            have hnnk : 0 ≤ (k : Rat) / ((2 ^ n : Nat) : Rat) :=
              rat_div_nonneg (rat_natCast_nonneg k) (rat_natCast_nonneg (2 ^ n))
            have hle : ∀ (A B C D : Rat), A ≤ B + C + D → 0 ≤ (k : Rat) / ((2 ^ n : Nat) : Rat) →
                A ≤ B + ((k : Rat) / ((2 ^ n : Nat) : Rat) + C) + D := fun _ _ _ _ h1 h2 => by grind
            exact hle _ _ _ _ hih' hnnk
          | none =>
            simp only [Dist.expect_map]
            have hlookup_mem : ∀ (l : RFTable (BitVec n × BitVec n) (BitVec n × BitVec n))
                (kv : (BitVec n × BitVec n) × (BitVec n × BitVec n)),
                kv ∈ l → (RFTable.lookup l kv.1).isSome = true := by
              intro l kv hkv
              induction l with
              | nil => cases hkv
              | cons a tl ihT =>
                rcases List.mem_cons.mp hkv with rfl | htl
                · simp [RFTable.lookup]
                · simp only [RFTable.lookup]
                  by_cases h : kv.1 = a.1
                  · simp [h]
                  · simp only [h, ↓reduceIte]; exact ihT htl
            have hpNotMem : p ∉ tbl.map Prod.fst := by
              intro hmem
              rcases List.mem_map.mp hmem with ⟨kv, hkv, rfl⟩
              have hneNone := hlookup_mem tbl kv hkv
              rw [hlk] at hneNone; cases hneNone
            have hstep : ∀ y : BitVec n × BitVec n,
                (OracleReduction.evalAdversaryState evalOp
                  (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)).queries
                  (kk y) ((p, y) :: tbl)).expect
                  (fun r => (rf1OnKeys allKeys).expect fun t₁ =>
                    if hasS1Fn (toFn t₁) (r.2.map Prod.fst) || hasS2Collision (r.2.map (fun e => e.2.1))
                    then (1 : Rat) else 0) ≤
                (if decide (y.1 ∈ tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) +
                (if hasS2Collision (tbl.map (fun e => e.2.1)) then (1 : Rat) else 0) +
                sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) (k + 1) m +
                ((((k + (m + 1)) * (k + (m + 1) - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat)) := by
              intro y
              have hih' := ihm (k + 1) (kk y) ((p, y) :: tbl) (hsub y)
                (by simp; omega) (by simp only [List.map_cons]; exact List.nodup_cons.mpr ⟨hpNotMem, hnd⟩)
              have hkm : k + 1 + m = k + (m + 1) := by omega
              rw [hkm] at hih'
              simp only [List.map_cons, hasS2Collision] at hih'
              have hbool : (if (decide (y.1 ∈ tbl.map (fun e => e.2.1)) || hasS2Collision (tbl.map (fun e => e.2.1))) = true
                    then (1 : Rat) else 0) ≤
                  (if decide (y.1 ∈ tbl.map (fun e => e.2.1)) = true then (1 : Rat) else 0) +
                  (if hasS2Collision (tbl.map (fun e => e.2.1)) = true then (1 : Rat) else 0) := by
                cases decide (y.1 ∈ tbl.map (fun e => e.2.1)) <;>
                  cases hasS2Collision (tbl.map (fun e => e.2.1)) <;> simp <;> grind
              grind
            have hexp := Dist.expect_mono (ComputableSample.uniformDist (BitVec n × BitVec n)) _ _ hstep
            rw [Dist.expect_add, Dist.expect_add, Dist.expect_add, Dist.expect_const, Dist.expect_const, Dist.expect_const] at hexp
            have hmemProb : (ComputableSample.uniformDist (BitVec n × BitVec n)).expect
                (fun y => if decide (y.1 ∈ tbl.map (fun e => e.2.1)) = true then (1 : Rat) else 0) ≤
                (k : Rat) / ((2 ^ n : Nat) : Rat) := by
              rw [ComputableSample.uniformDist_prod, ComputableSample.uniformDist_bitVec, Dist.expect_bind]
              have hconst : ∀ s₂ : BitVec n,
                  ((Dist.uniformBitVec n).map fun s₃ => (s₂, s₃)).expect
                    (fun y => if decide (y.1 ∈ tbl.map (fun e => e.2.1)) = true then (1 : Rat) else 0) =
                  (if decide (s₂ ∈ tbl.map (fun e => e.2.1)) = true then (1 : Rat) else 0) := by
                intro s₂
                rw [Dist.expect_map]
                exact Dist.expect_const (Dist.uniformBitVec n)
                  (if decide (s₂ ∈ tbl.map (fun e => e.2.1)) = true then (1 : Rat) else 0)
              simp only [hconst]
              have hm := uniformBitVec_mem_le n (tbl.map (fun e => e.2.1))
              unfold Dist.probEvent at hm
              have hlenMap : (tbl.map (fun e => e.2.1)).length = tbl.length := List.length_map _
              rw [hlenMap] at hm
              have hinv : 0 ≤ (((2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg (2 ^ n))
              have hleR : (tbl.length : Rat) ≤ (k : Rat) := by
                have hk : k = tbl.length + (k - tbl.length) := by omega
                rw [hk]
                have hcast : ((tbl.length + (k - tbl.length) : Nat) : Rat) = (tbl.length : Rat) + ((k - tbl.length : Nat) : Rat) := by grind
                rw [hcast]
                have hnn := rat_natCast_nonneg (k - tbl.length)
                grind
              rw [Rat.div_def] at hm ⊢
              have hd := Rat.mul_nonneg (show 0 ≤ (k : Rat) - (tbl.length : Rat) by grind) hinv
              grind
            have hsumStep : sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) k (m + 1) =
                (k : Rat) / ((2 ^ n : Nat) : Rat) + sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) (k + 1) m := rfl
            rw [hsumStep]
            have hcombine : ∀ (A B C D E F : Rat), A ≤ B + C + D + E → B ≤ F → A ≤ C + (F + D) + E :=
              fun _ _ _ _ _ _ h1 h2 => by grind
            exact hcombine _ _ _ _ _ _ hexp hmemProb

/-- Core bad-event probability bound for `feistelBadCoupling n`:
for any `q`-query adversary `D`, `Pr[bad] ≤ q(q - 1) / 2^n`. -/
private theorem feistel_probBad_le {n : Nat} (q : Nat)
    (D : AdversaryComp Op (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool)
    (hD : AdversaryQueryLe (.ofNat q) D) :
    (feistelBadCoupling n).probBad evalOp D ≤
    (((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat)) := by
  have hinitCons : (({ cache := [], t₁ := [], t₂ := [], t₃ := [], bad := false } : FeistelJoint n).bad = false) →
      FeistelConsistent ({ cache := [], t₁ := [], t₂ := [], t₃ := [], bad := false } : FeistelJoint n) := by
    intro _
    exact ⟨fun _ _ h => (by cases h),
      fun _ h => (by simp [RFTable.lookup] at h),
      fun _ h => (by simp [RFTable.lookup] at h),
      fun _ h => (by simp [RFTable.lookup] at h)⟩
  have hbase := feistel_runJointLeft_le (evalOp := evalOp) D
    { cache := [], t₁ := [], t₂ := [], t₃ := [], bad := false } hinitCons
  unfold BadEventCoupling.probBad
  simp only [feistelBadCoupling, Dist.probEvent, Dist.pure_bind]
  refine Rat.le_trans hbase ?_
  have hcompEmpty : completeRF1 ([] : RFTable (BitVec n) (BitVec n)) = rf1OnKeys (allSampleElems (BitVec n)) := by
    dsimp only [completeRF1, feistelRemaining]
    have hfilt : (allSampleElems (BitVec n)).filter
        (fun r => (RFTable.lookup ([] : RFTable (BitVec n) (BitVec n)) r).isNone) = allSampleElems (BitVec n) := by
      rw [List.filter_eq_self]; intro x _; rfl
    rw [hfilt]
    exact Dist.map_id _
  rw [hcompEmpty, Dist.expect_map]
  simp only [Bool.false_or]
  rw [Dist.expect_bind_comm]
  have hfinal := feistel_rf2n_collision_le (evalOp := evalOp) q 0 D [] hD (Nat.le_refl 0) List.nodup_nil
  simp only [List.map_nil, hasS2Collision, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at hfinal
  have hsumLin : sumStepErrFrom (fun j => (j : Rat) / ((2 ^ n : Nat) : Rat)) 0 q =
      ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
    have hfun : (fun j : Nat => (j : Rat) / ((2 ^ n : Nat) : Rat)) =
        (fun j : Nat => (j : Rat) * ((1 : Rat) / ((2 ^ n : Nat) : Rat))) := by
      funext j; rw [Rat.div_def, Rat.div_def]; grind
    rw [hfun]
    have hlin := sumStepErr_linear ((1 : Rat) / ((2 ^ n : Nat) : Rat)) q
    unfold sumStepErr at hlin
    rw [hlin, Rat.div_def, Rat.div_def]
    grind
  rw [hsumLin] at hfinal
  have hdouble : ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
      ((q * (q - 1) / 2 : Nat) : Rat) / ((2 ^ n : Nat) : Rat) =
      ((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat) := by
    have heven : 2 * (q * (q - 1) / 2) = q * (q - 1) := by
      cases q with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        have hdiv : 2 ∣ (m + 1) * m := by
          have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
          rcases hm2 with h0 | h1
          · refine ⟨(m + 1) * (m / 2), ?_⟩
            have : m = 2 * (m / 2) := by omega
            grind
          · refine ⟨((m + 1) / 2) * m, ?_⟩
            have : m + 1 = 2 * ((m + 1) / 2) := by omega
            grind
        exact Nat.mul_div_cancel' hdiv
    have hcast : ((q * (q - 1) : Nat) : Rat) =
        ((q * (q - 1) / 2 : Nat) : Rat) + ((q * (q - 1) / 2 : Nat) : Rat) := by
      have : q * (q - 1) = q * (q - 1) / 2 + q * (q - 1) / 2 := by omega
      rw [this]; grind
    rw [hcast, Rat.div_def, Rat.div_def]
    grind
  grind

/-- **Tight Information-Theoretic 3-Round Luby–Rackoff Core**:
`ObsClose (feistelHybrid3 n) (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)) (.ofNat q) ((q * (q - 1)) / 2^n)`! -/
theorem feistel3_it_tight (n q : Nat) :
    ObsClose (feistelHybrid3 n)
      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n))
      (.ofNat q) (((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat)) := by
  apply ObsClose.symm
  intro OpI' Op' evalOp' D' hD'
  have hfund := (feistelBadCoupling n).fundamental evalOp' D'
  have hbad := feistel_probBad_le (evalOp := evalOp') q D' hD'
  exact Rat.le_trans hfund hbad

/-- **Coarse Information-Theoretic 3-Round Luby–Rackoff Core** (for leaderboard comparison):
weakened bound `(2 * q * q) / 2^n`. -/
theorem feistel3_it_coarse (n q : Nat) :
    ObsClose (feistelHybrid3 n)
      (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n))
      (.ofNat q) (((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat)) := by
  apply ObsClose.mono_delta (feistel3_it_tight n q)
  have hnat : q * (q - 1) ≤ 2 * q * q := by
    have h1 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    have h2 : q * q ≤ 2 * q * q := Nat.mul_le_mul_right q (by omega)
    exact Nat.le_trans h1 h2
  have hinv : 0 ≤ (((2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (rat_natCast_nonneg (2 ^ n))
  have hleR : ((q * (q - 1) : Nat) : Rat) ≤ ((2 * q * q : Nat) : Rat) := by
    have hk : 2 * q * q = q * (q - 1) + (2 * q * q - q * (q - 1)) := by omega
    rw [hk]
    have hcast : ((q * (q - 1) + (2 * q * q - q * (q - 1)) : Nat) : Rat) =
        ((q * (q - 1) : Nat) : Rat) + ((2 * q * q - q * (q - 1) : Nat) : Rat) := by grind
    rw [hcast]
    have hnn := rat_natCast_nonneg (2 * q * q - q * (q - 1))
    grind
  rw [Rat.div_def, Rat.div_def]
  have hd := Rat.mul_nonneg (show 0 ≤ ((2 * q * q : Nat) : Rat) - ((q * (q - 1) : Nat) : Rat) by grind) hinv
  grind

/-! ## 5. Full End-to-End 3-Round Luby–Rackoff Proofs (Tight vs. Coarse) -/

/-- Shared 3-round computational PRF prefix (`feistelHybrid0 → feistelHybrid3`). -/
private def feistel3_prf_prefix {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    IndProof evalOp (SecurePRFAssumptions F) WinAssumptions.empty (.ofNat q)
      (feistelHybrid0 F) (feistelHybrid3 n) :=
  IndProof.trans (feistelHybrid1 F) (.ofNat q)
    (IndProof.trans ((feistel3_red1 F).apply evalOp F.realOracle) (.ofNat q)
      (IndProof.ofObsEq (ObsClose.symm (feistel_hop1_left F)))
      (IndProof.trans ((feistel3_red1 F).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n))) (.ofNat q)
        (IndProof.reduction (feistel3_red1 F) (.ofNat q) (.ofNat q) (feistel3_red1_queryBound F q)
          (IndProof.assumption () (.ofNat q)))
        (IndProof.ofObsEq (feistel_hop1_right F))))
    (IndProof.trans (feistelHybrid2 F) (.ofNat q)
      (IndProof.trans ((feistel3_red2 F).apply evalOp F.realOracle) (.ofNat q)
        (IndProof.ofObsEq (ObsClose.symm (feistel_hop2_left F)))
        (IndProof.trans ((feistel3_red2 F).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n))) (.ofNat q)
          (IndProof.reduction (feistel3_red2 F) (.ofNat q) (.ofNat q) (feistel3_red2_queryBound F q)
            (IndProof.assumption () (.ofNat q)))
          (IndProof.ofObsEq (feistel_hop2_right F))))
      (IndProof.trans ((feistel3_red3 n).apply evalOp F.realOracle) (.ofNat q)
        (IndProof.ofObsEq (ObsClose.symm (feistel_hop3_left F)))
        (IndProof.trans ((feistel3_red3 n).apply evalOp (PRF.randomFunctionOracle (BitVec n) (BitVec n))) (.ofNat q)
          (IndProof.reduction (feistel3_red3 n) (.ofNat q) (.ofNat q) (feistel3_red3_queryBound n q)
            (IndProof.assumption () (.ofNat q)))
          (IndProof.ofObsEq (feistel_hop3_right n)))))

/-- **Tight 3-Round Luby–Rackoff Feistel PRP Proof (`feistel3_prp_tight_proof`)**:
weight `3` against `SecurePRF F`, exact statistical loss `q(q-1)/2^n + q(q-1)/(2·2^(2n))`! -/
def feistel3_prp_tight_proof {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    IndProof evalOp (SecurePRFAssumptions F) WinAssumptions.empty (.ofNat q)
      (SecurePRP (feistel3 F)).left (SecurePRP (feistel3 F)).right :=
  IndProof.trans (feistelHybrid3 n) (.ofNat q)
    (feistel3_prf_prefix F q)
    (IndProof.trans (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)) (.ofNat q)
      (IndProof.obsClose (.ofNat q) (((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat))
        (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
        (feistel3_it_tight n q))
      (IndProof.obsClose (.ofNat q)
        ((((q * (q - 1)) / 2 : Nat) : Rat) / ((ComputableSample.card (BitVec n × BitVec n) : Nat) : Rat))
        (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
        (prf_prp_switching (BitVec n × BitVec n) q)))

/-- **Coarse 3-Round Luby–Rackoff Feistel PRP Proof (`feistel3_prp_coarse_proof`)**
(for Leaderboard comparison against `feistel3_prp_tight_proof`):
weight `3` against `SecurePRF F`, coarse statistical loss `2q²/2^n + q²/2^(2n)`. -/
def feistel3_prp_coarse_proof {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    IndProof evalOp (SecurePRFAssumptions F) WinAssumptions.empty (.ofNat q)
      (SecurePRP (feistel3 F)).left (SecurePRP (feistel3 F)).right :=
  IndProof.trans (feistelHybrid3 n) (.ofNat q)
    (feistel3_prf_prefix F q)
    (IndProof.trans (PRF.randomFunctionOracle (BitVec n × BitVec n) (BitVec n × BitVec n)) (.ofNat q)
      (IndProof.obsClose (.ofNat q) (((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat))
        (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
        (feistel3_it_coarse n q))
      (IndProof.obsClose (.ofNat q)
        (((q * q : Nat) : Rat) / ((ComputableSample.card (BitVec n × BitVec n) : Nat) : Rat))
        (rat_div_nonneg (rat_natCast_nonneg _) (rat_natCast_nonneg _))
        (prf_prp_switching_coarse (BitVec n × BitVec n) q)))

/-- Exact statistical loss of the tight Luby–Rackoff proof. -/
theorem feistel3_prp_tight_statLoss {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    (compileInd (feistel3_prp_tight_proof (evalOp := evalOp) F q)).statLoss =
    ((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    (((q * (q - 1)) / 2 : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat) := by
  simp only [feistel3_prp_tight_proof, feistel3_prf_prefix, compileInd, IndReductionBundle.append,
    IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndProof.ofObsEq,
    ComputableSample.card]
  grind

/-- Exact statistical loss of the coarse Luby–Rackoff proof. -/
theorem feistel3_prp_coarse_statLoss {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) :
    (compileInd (feistel3_prp_coarse_proof (evalOp := evalOp) F q)).statLoss =
    ((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    ((q * q : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat) := by
  simp only [feistel3_prp_coarse_proof, feistel3_prf_prefix, compileInd, IndReductionBundle.append,
    IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndProof.ofObsEq,
    ComputableSample.card]
  grind

/-- **Tight 3-Round Luby–Rackoff Master Security Theorem (`feistel3_prp_tight_security`)**:
for any `q`-query PRP distinguisher `D`,
`unsignedAdvantage D (feistel3 F).realOracle (idealPRPOracle (BitVec n × BitVec n))`
`≤ 3 * unsignedAdvantage (feistel3_prf_red F |>.applyToAdversary D) F.realOracle RF + q(q-1)/2^n + q(q-1)/(2·2^(2n))`! -/
theorem feistel3_prp_tight_security {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat)
    (D : AdversaryComp Op (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool)
    (hD : AdversaryQueryLe (.ofNat q) D) :
    unsignedAdvantage evalOp D (SecurePRP (feistel3 F)).left (SecurePRP (feistel3 F)).right ≤
    (3 : Rat) * unsignedAdvantage evalOp ((feistel3_prf_red (Op := Op) F).applyToAdversary D)
      F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) +
    ((q * (q - 1) : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    (((q * (q - 1)) / 2 : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat) := by
  have hsound := computationalSoundness_ind (feistel3_prp_tight_proof (evalOp := evalOp) F q) D hD
  have hstat := feistel3_prp_tight_statLoss (evalOp := evalOp) F q
  have hwin : (compileInd (feistel3_prp_tight_proof (evalOp := evalOp) F q)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  let rf := ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := feistel3_red1 F, flip := false })
    (ReductionFamily.append
      (ReductionFamily.single (Op := Op) { red := feistel3_red2 F, flip := false })
      (ReductionFamily.single (Op := Op) { red := feistel3_red3 n, flip := false }))
  have hred : (compileInd (feistel3_prp_tight_proof (evalOp := evalOp) F q)).indUnsignedSum evalOp D =
      (reductionFamilyWeightedAdvantage evalOp rf D F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, SecurePRFAssumptions, IndAssumptions.single,
      feistel3_prp_tight_proof, feistel3_prf_prefix, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single,
      OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary, rf]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [h0]; congr 1; grind
  have hcomb : (reductionFamilyWeightedAdvantage evalOp rf D F.realOracle
      (PRF.randomFunctionOracle (BitVec n) (BitVec n))).abs =
      (3 : Rat) * unsignedAdvantage evalOp ((feistel3_prf_red (Op := Op) F).applyToAdversary D)
        F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    change (reductionFamilyWeightedAdvantage evalOp rf D _ _).abs =
      (rf.weight : Rat) * unsignedAdvantage evalOp ((rf.combine (Nat.zero_lt_succ 2)).applyToAdversary D) _ _
    exact reductionFamilyWeightedAdvantage_abs_combine evalOp rf (Nat.zero_lt_succ 2) D _ _
  rw [hred, hcomb, hwin, hstat] at hsound
  grind

/-- **Coarse 3-Round Luby–Rackoff Master Security Theorem (`feistel3_prp_coarse_security`)**
(for Leaderboard comparison against `feistel3_prp_tight_security`):
same weight-3 reduction `feistel3_prf_red F`, coarse statistical loss `2q²/2^n + q²/2^(2n)`. -/
theorem feistel3_prp_coarse_security {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat)
    (D : AdversaryComp Op (PRFSpec (BitVec n × BitVec n) (BitVec n × BitVec n)) Bool)
    (hD : AdversaryQueryLe (.ofNat q) D) :
    unsignedAdvantage evalOp D (SecurePRP (feistel3 F)).left (SecurePRP (feistel3 F)).right ≤
    (3 : Rat) * unsignedAdvantage evalOp ((feistel3_prf_red (Op := Op) F).applyToAdversary D)
      F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) +
    ((2 * q * q : Nat) : Rat) / ((2 ^ n : Nat) : Rat) +
    ((q * q : Nat) : Rat) / ((2 ^ n * 2 ^ n : Nat) : Rat) := by
  have hsound := computationalSoundness_ind (feistel3_prp_coarse_proof (evalOp := evalOp) F q) D hD
  have hstat := feistel3_prp_coarse_statLoss (evalOp := evalOp) F q
  have hwin : (compileInd (feistel3_prp_coarse_proof (evalOp := evalOp) F q)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  let rf := ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := feistel3_red1 F, flip := false })
    (ReductionFamily.append
      (ReductionFamily.single (Op := Op) { red := feistel3_red2 F, flip := false })
      (ReductionFamily.single (Op := Op) { red := feistel3_red3 n, flip := false }))
  have hred : (compileInd (feistel3_prp_coarse_proof (evalOp := evalOp) F q)).indUnsignedSum evalOp D =
      (reductionFamilyWeightedAdvantage evalOp rf D F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n))).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, SecurePRFAssumptions, IndAssumptions.single,
      feistel3_prp_coarse_proof, feistel3_prf_prefix, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single,
      OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary, rf]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [h0]; congr 1; grind
  have hcomb : (reductionFamilyWeightedAdvantage evalOp rf D F.realOracle
      (PRF.randomFunctionOracle (BitVec n) (BitVec n))).abs =
      (3 : Rat) * unsignedAdvantage evalOp ((feistel3_prf_red (Op := Op) F).applyToAdversary D)
        F.realOracle (PRF.randomFunctionOracle (BitVec n) (BitVec n)) := by
    change (reductionFamilyWeightedAdvantage evalOp rf D _ _).abs =
      (rf.weight : Rat) * unsignedAdvantage evalOp ((rf.combine (Nat.zero_lt_succ 2)).applyToAdversary D) _ _
    exact reductionFamilyWeightedAdvantage_abs_combine evalOp rf (Nat.zero_lt_succ 2) D _ _
  rw [hred, hcomb, hwin, hstat] at hsound
  grind

/-- **Strict Dominance**: for every `q ≥ 1` and every `n`, the tight Luby–Rackoff proof achieves
strictly smaller statistical loss than the coarse proof (with the exact same weight-3 reduction!). -/
theorem feistel3_tight_strictly_dominates_coarse {Key : Type} {n : Nat} [ComputableSample Key]
    (F : PRF Key (BitVec n) (BitVec n)) (q : Nat) (hq : 1 ≤ q) :
    (compileInd (feistel3_prp_tight_proof (evalOp := evalOp) F q)).statLoss <
    (compileInd (feistel3_prp_coarse_proof (evalOp := evalOp) F q)).statLoss := by
  have hnatPos : ∀ m : Nat, 0 < m → (0 : Rat) < (m : Rat) := fun m hm => by
    have hne : (m : Rat) ≠ 0 := rat_natCast_ne_zero hm
    have hnn : (0 : Rat) ≤ (m : Rat) := rat_natCast_nonneg m
    grind
  rw [feistel3_prp_tight_statLoss, feistel3_prp_coarse_statLoss]
  have hpos1 : (0 : Rat) < ((2 ^ n : Nat) : Rat) := hnatPos _ (Nat.two_pow_pos n)
  have hpos2 : (0 : Rat) < ((2 ^ n * 2 ^ n : Nat) : Rat) :=
    hnatPos _ (Nat.mul_pos (Nat.two_pow_pos n) (Nat.two_pow_pos n))
  have hlt1 : q * (q - 1) < 2 * q * q := by
    have h1 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    have h2 : 0 < q * q := Nat.mul_pos (by omega) (by omega)
    have h3 : 2 * q * q = q * q + q * q := by grind
    omega
  have hle2 : q * (q - 1) / 2 ≤ q * q := by
    have h1 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    omega
  have hlt1R : ((q * (q - 1) : Nat) : Rat) < ((2 * q * q : Nat) : Rat) := by
    have hd : 2 * q * q = q * (q - 1) + (2 * q * q - q * (q - 1)) := by omega
    have hposd : (0 : Rat) < ((2 * q * q - q * (q - 1) : Nat) : Rat) := hnatPos _ (by omega)
    have hcast : ((2 * q * q : Nat) : Rat) =
        ((q * (q - 1) : Nat) : Rat) + ((2 * q * q - q * (q - 1) : Nat) : Rat) := by
      rw [hd]; grind
    grind
  have hle2R : (((q * (q - 1) / 2 : Nat) : Rat)) ≤ ((q * q : Nat) : Rat) := by
    have hd : q * q = q * (q - 1) / 2 + (q * q - q * (q - 1) / 2) := by omega
    have hnn := rat_natCast_nonneg (q * q - q * (q - 1) / 2)
    have hcast : ((q * q : Nat) : Rat) =
        ((q * (q - 1) / 2 : Nat) : Rat) + ((q * q - q * (q - 1) / 2 : Nat) : Rat) := by
      rw [hd]; grind
    grind
  have hinv1 : (0 : Rat) < (((2 ^ n : Nat) : Rat))⁻¹ := by
    have hne : ((2 ^ n : Nat) : Rat) ≠ 0 := by grind
    have hnn := rat_inv_nonneg (Rat.le_of_lt hpos1)
    have hne0 : (((2 ^ n : Nat) : Rat))⁻¹ ≠ 0 := by
      intro hz
      have h1 : ((2 ^ n : Nat) : Rat) * (((2 ^ n : Nat) : Rat))⁻¹ = 1 := Rat.mul_inv_cancel _ hne
      rw [hz] at h1; grind
    grind
  have hinv2 : (0 : Rat) ≤ (((2 ^ n * 2 ^ n : Nat) : Rat))⁻¹ := rat_inv_nonneg (Rat.le_of_lt hpos2)
  rw [Rat.div_def, Rat.div_def, Rat.div_def, Rat.div_def]
  have hd1 : (0 : Rat) < (((2 * q * q : Nat) : Rat) - ((q * (q - 1) : Nat) : Rat)) * (((2 ^ n : Nat) : Rat))⁻¹ :=
    Rat.mul_pos (by grind) hinv1
  have hd2 : (0 : Rat) ≤ (((q * q : Nat) : Rat) - ((q * (q - 1) / 2 : Nat) : Rat)) * (((2 ^ n * 2 ^ n : Nat) : Rat))⁻¹ :=
    Rat.mul_nonneg (by grind) hinv2
  grind

end LubyRackoffFeistel

end ConstructiveReductions.Examples
