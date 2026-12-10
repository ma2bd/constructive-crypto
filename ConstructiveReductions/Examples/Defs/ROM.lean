import ConstructiveReductions.Examples.Defs.PRF
import ConstructiveReductions.Examples.Defs.PubEnc

/-!
# Programmable Random Oracle Model (`ConstructiveReductions.Examples.Defs.ROM`)

Provides reusable Random Oracle Model (ROM) combinators plus a complete constructive
**Hashed ElGamal `OTUC-ROM` from `DDH`** proof demonstrating a shared programmable random oracle
queried simultaneously by both the encryption scheme and the adversary:

- `ROMSpec X Y`: query specification for a random oracle `H : X → Y`.
- `romOracle X Y`: lazy ideal random oracle (`PRF.randomFunctionOracle X Y`).
- `ROMSchemeSpec O X Y`: combined oracle exposing scheme queries (`.inl`) and ROM queries (`.inr`).
- `withROM X Y scheme`: attaches an independent random oracle to any `OracleImpl O`.
- `hashedElGamalROMReal` / `hashedElGamalROMIdeal`: Hashed ElGamal (`c = (g^r, m ⊕ H(pk^r))`)
  sharing a live random oracle `H : G → BitVec n` with the adversary!
- `ddh_hashedElGamal_rom_red`: standalone **zero-`Classical.choice`** programmable-ROM reduction
  compiling any Hashed ElGamal ROM distinguisher into a DDH distinguisher!
- `ddh_hashedElGamal_rom_security`: proves `adv(D, HashedElGamal-OTUC-ROM) ≤ adv(R(D), DDH) + q / |G|`
  for every `q`-query ROM adversary `D`!
-/

namespace ConstructiveReductions.Examples

/-! ## 1. Reusable Random Oracle Model Combinators -/

/-- Query specification for a random oracle `H : X → Y`. -/
abbrev ROMSpec (X Y : Type) : OracleSpec X := PRFSpec X Y

/-- Standard lazy random oracle implementation `H : X → Y`. -/
def romOracle (X Y : Type) [DecidableEq X] [ComputableSample Y] : OracleImpl (ROMSpec X Y) :=
  PRF.randomFunctionOracle X Y

/-- Combined oracle specification exposing protocol queries `.inl q` and random oracle queries `.inr x`. -/
abbrev ROMSchemeSpec {I : Type} (O : OracleSpec I) (X Y : Type) : OracleSpec (I ⊕ X) :=
  fun
    | .inl q => O q
    | .inr x => ROMSpec X Y x

/-- Attach an independent lazy random oracle `H : X → Y` alongside any `OracleImpl O`. -/
def withROM {I : Type} {O : OracleSpec I} (X Y : Type) [DecidableEq X] [ComputableSample Y]
    (scheme : OracleImpl O) : OracleImpl (ROMSchemeSpec O X Y) where
  stateType := scheme.stateType × RFTable X Y
  initialState := scheme.initialState.map (fun s => (s, []))
  queries q st :=
    match q with
    | .inl q₁ => (scheme.queries q₁ st.1).map (fun (r, s') => (r, (s', st.2)))
    | .inr x  =>
      match RFTable.lookup st.2 x with
      | some y => Dist.pure (y, st)
      | none   => (ComputableSample.uniformDist Y).map (fun y => (y, (st.1, (x, y) :: st.2)))

/-! ## 2. Programmable-ROM Showcase: Hashed ElGamal `OTUC-ROM` from `DDH` -/

section HashedElGamalROM

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Oracle specification for Hashed ElGamal `OTUC-ROM`:
- `.inl (.inl ())` (`getPK`): returns public key `g^a : G`,
- `.inl (.inr m)` (`enc`): encrypts `m : BitVec n` (at most once) returning `Option (G × BitVec n)`,
- `.inr x` (`H`): queries the shared random oracle `H : G → BitVec n`. -/
abbrev HashedElGamalROMSpec (G : Type) (n : Nat) :
    OracleSpec ((Unit ⊕ BitVec n) ⊕ G) :=
  ROMSchemeSpec (pairSpec Unit G (BitVec n) (Option (G × BitVec n))) G (BitVec n)

/-- Lazy random oracle lookup/insert step `H : G → BitVec n`. -/
private def romStep {G : Type} [DecidableEq G] (n : Nat) (x : G) (tbl : RFTable G (BitVec n)) :
    Dist (BitVec n × RFTable G (BitVec n)) :=
  match RFTable.lookup tbl x with
  | some y => Dist.pure (y, tbl)
  | none   => (Dist.uniformBitVec n).map (fun y => (y, (x, y) :: tbl))

/-- Real Hashed ElGamal `OTUC-ROM` oracle sharing `H : G → BitVec n` between encryption and adversary:
on first `.inl (.inr m)`, samples `r ← Fin |G|`, queries `pad ← H(pk^r)`, and returns `some (g^r, m ^^^ pad)`. -/
def hashedElGamalROMReal (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    OracleImpl (HashedElGamalROMSpec G n) where
  stateType := G × Bool × RFTable G (BitVec n)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).map fun a => (grp.pow grp.gen a.val, false, [])
  queries q st :=
    match q with
    | .inl (.inl ()) => Dist.pure (st.1, st)
    | .inl (.inr m) =>
      if st.2.1 then Dist.pure (none, st)
      else
        (Dist.uniformFin grp.order grp.order_pos).bind fun r =>
        (romStep n (grp.pow st.1 r.val) st.2.2).map fun (pad, tbl') =>
          (some (grp.pow grp.gen r.val, m ^^^ pad), (st.1, true, tbl'))
    | .inr x =>
      (romStep n x st.2.2).map fun (y, tbl') => (y, (st.1, st.2.1, tbl'))

/-- Ideal Hashed ElGamal `OTUC-ROM` oracle:
on first `.inl (.inr m)`, returns `some (g^r, u)` for fresh uniform `r ← Fin |G|` and `u ← BitVec n`
completely independent of `m` and `H`! -/
def hashedElGamalROMIdeal (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    OracleImpl (HashedElGamalROMSpec G n) where
  stateType := G × Bool × RFTable G (BitVec n)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).map fun a => (grp.pow grp.gen a.val, false, [])
  queries q st :=
    match q with
    | .inl (.inl ()) => Dist.pure (st.1, st)
    | .inl (.inr _) =>
      if st.2.1 then Dist.pure (none, st)
      else
        (Dist.uniformFin grp.order grp.order_pos).bind fun r =>
        (Dist.uniformBitVec n).map fun u =>
          (some (grp.pow grp.gen r.val, u), (st.1, true, st.2.2))
    | .inr x =>
      (romStep n x st.2.2).map fun (y, tbl') => (y, (st.1, st.2.1, tbl'))

/-- **Hashed ElGamal `OTUC-ROM`** indistinguishability game. -/
def HashedElGamalOTUCROM (G : Type) [FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    IndGame (HashedElGamalROMSpec G n) where
  left  := hashedElGamalROMReal G n
  right := hashedElGamalROMIdeal G n

/-- Explicit computable **programmable-ROM reduction** from Hashed ElGamal `OTUC-ROM` to `DDH`:
maintains a local lazy `RFTable G (BitVec n)` simulating `H`, embeds the DDH challenge `(g^a, g^b, g^z)`
into the single encryption query as `(g^b, m ^^^ H(g^z))`, and answers all adversary ROM queries `.inr x`
consistently from the local table! -/
def ddhToHashedElGamalROMRed (G : Type) [DecidableEq G] (n : Nat) :
    OracleReduction Op (DDHSpec G) (HashedElGamalROMSpec G n) where
  stateType := Bool × RFTable G (BitVec n)
  initialState := Comp.pure (false, [])
  queries q :=
    match q with
    | .inl (.inl ()) =>
      (ReductionComp.query ()).bind fun t => Comp.pure t.1
    | .inl (.inr m) =>
      ReductionComp.get.bind fun st =>
      if st.1 then Comp.pure none
      else
        (ReductionComp.query ()).bind fun t =>
        match RFTable.lookup st.2 t.2.2 with
        | some pad =>
          (ReductionComp.set (true, st.2)).bind fun _ =>
          Comp.pure (some (t.2.1, m ^^^ pad))
        | none =>
          (ReductionComp.sample (BitVec n)).bind fun pad =>
          (ReductionComp.set (true, (t.2.2, pad) :: st.2)).bind fun _ =>
          Comp.pure (some (t.2.1, m ^^^ pad))
    | .inr x =>
      ReductionComp.get.bind fun st =>
      match RFTable.lookup st.2 x with
      | some y => Comp.pure y
      | none =>
        (ReductionComp.sample (BitVec n)).bind fun y =>
        (ReductionComp.set (st.1, (x, y) :: st.2)).bind fun _ =>
        Comp.pure y

/-- Standalone **zero-`Classical.choice`** programmable-ROM DDH distinguisher for Hashed ElGamal! -/
def ddh_hashedElGamal_rom_red (G : Type) [DecidableEq G] (n : Nat) :
    WinReduction Op (DDHSpec G) (HashedElGamalROMSpec G n) Bool Bool :=
  WinReduction.ofOriented { red := ddhToHashedElGamalROMRed G n, flip := false }

#audit_constructive ddh_hashedElGamal_rom_red

/-- Intermediate eager-real Hashed ElGamal ROM oracle: pre-samples `some (g^b, g^(a*b))` at setup
and clears it to `none` after answering the single challenge encryption query. -/
private def hashedElGamalEagerReal (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    OracleImpl (HashedElGamalROMSpec G n) where
  stateType := G × Option (G × G) × RFTable G (BitVec n)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).map fun b =>
      (grp.pow grp.gen a.val, some (grp.pow grp.gen b.val, grp.pow grp.gen (a.val * b.val)), [])
  queries q st :=
    match q with
    | .inl (.inl ()) => Dist.pure (st.1, st)
    | .inl (.inr m) =>
      match st.2.1 with
      | none => Dist.pure (none, st)
      | some (gb, gz) =>
        (romStep n gz st.2.2).map fun (pad, tbl') =>
          (some (gb, m ^^^ pad), (st.1, none, tbl'))
    | .inr x =>
      (romStep n x st.2.2).map fun (y, tbl') => (y, (st.1, st.2.1, tbl'))

/-- Intermediate eager-ideal Hashed ElGamal ROM oracle: pre-samples `some (g^b, g^c)` at setup
and answers `enc` with `(g^b, m ^^^ H(g^c))`. -/
private def hashedElGamalEagerIdeal (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    OracleImpl (HashedElGamalROMSpec G n) where
  stateType := G × Option (G × G) × RFTable G (BitVec n)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
    (Dist.uniformFin grp.order grp.order_pos).map fun c =>
      (grp.pow grp.gen a.val, some (grp.pow grp.gen b.val, grp.pow grp.gen c.val), [])
  queries q st :=
    match q with
    | .inl (.inl ()) => Dist.pure (st.1, st)
    | .inl (.inr m) =>
      match st.2.1 with
      | none => Dist.pure (none, st)
      | some (gb, gz) =>
        (romStep n gz st.2.2).map fun (pad, tbl') =>
          (some (gb, m ^^^ pad), (st.1, none, tbl'))
    | .inr x =>
      (romStep n x st.2.2).map fun (y, tbl') => (y, (st.1, st.2.1, tbl'))

/-- Hop 1: `hashedElGamalROMReal ≈ hashedElGamalEagerReal` via lazy→eager randomized abstraction. -/
private theorem hashedElGamal_real_obsEq_eager (G : Type) [grp : FiniteCyclicGroup G]
    [DecidableEq G] (n : Nat) :
    ObsEq (hashedElGamalROMReal G n) (hashedElGamalEagerReal G n) := by
  obs_eq_by_rand_abstraction (fun st : G × Bool × RFTable G (BitVec n) =>
    if st.2.1 then Dist.pure (st.1, none, st.2.2)
    else (Dist.uniformFin grp.order grp.order_pos).map fun b =>
      (st.1, some (grp.pow grp.gen b.val, grp.pow st.1 b.val), st.2.2))
  refine ⟨?_, ?_⟩
  · simp only [hashedElGamalROMReal, hashedElGamalEagerReal, Dist.bind_map, Bool.false_eq_true, ↓reduceIte]
    apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
    funext a
    apply congrArg (Dist.map · (Dist.uniformFin grp.order grp.order_pos))
    funext b
    rw [grp.pow_mul]
  · intro q ⟨pk, used, tbl⟩
    cases q with
    | inl q₁ =>
      cases q₁ with
      | inl u =>
        cases u
        cases used <;> simp [hashedElGamalROMReal, hashedElGamalEagerReal, bindSecond,
          Dist.pure_bind, Dist.map]
      | inr m =>
        cases used with
        | true =>
          simp [hashedElGamalROMReal, hashedElGamalEagerReal, bindSecond, Dist.pure_bind]
        | false =>
          simp only [hashedElGamalROMReal, hashedElGamalEagerReal, bindSecond,
            Bool.false_eq_true, ↓reduceIte, Dist.bind_map, Dist.bind_assoc]
          apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
          funext b
          simp only [Dist.map, Dist.pure_bind]
    | inr x =>
      cases used with
      | true =>
        simp [hashedElGamalROMReal, hashedElGamalEagerReal, bindSecond, Dist.pure_bind, Dist.map]
      | false =>
        simp only [hashedElGamalROMReal, hashedElGamalEagerReal, Dist.map, Dist.bind_assoc,
          Dist.pure_bind, bindSecond, Bool.false_eq_true, ↓reduceIte]
        rw [Dist.bind_comm]

/-- Hop 2: `ddhToHashedElGamalROMRed ◇ ddhRealOracle ≈ hashedElGamalEagerReal`. -/
private theorem hashedElGamal_redReal_obsEq_eager (G : Type) [grp : FiniteCyclicGroup G]
    [DecidableEq G] (n : Nat) :
    ObsEq ((ddhToHashedElGamalROMRed (Op := Op) G n).apply evalOp (ddhRealOracle G))
      (hashedElGamalEagerReal G n) := by
  obs_eq_by_abstraction (fun st : (Bool × RFTable G (BitVec n)) × (G × G × G) =>
    (st.2.1, if st.1.1 then none else some (st.2.2.1, st.2.2.2), st.1.2))
  refine ⟨?_, ?_⟩
  · simp only [OracleReduction.apply, ddhToHashedElGamalROMRed, ddhRealOracle,
      hashedElGamalEagerReal, OracleReduction.evalAdversaryState, Dist.map, Dist.bind_assoc,
      Dist.pure_bind, Bool.false_eq_true, ↓reduceIte]
  · intro q ⟨⟨used, tbl⟩, ⟨ga, gb, gz⟩⟩
    cases q with
    | inl q₁ =>
      cases q₁ with
      | inl u => cases u; rfl
      | inr m =>
        cases used with
        | true => rfl
        | false =>
          simp only [OracleReduction.apply, ddhToHashedElGamalROMRed, ddhRealOracle,
            hashedElGamalEagerReal, romStep, ReductionComp.get, ReductionComp.set,
            ReductionComp.query, ReductionComp.sample, Comp.query, Comp.bind,
            OracleReduction.evalReduction, Dist.pure_bind, Bool.false_eq_true, ↓reduceIte]
          cases RFTable.lookup tbl gz with
          | some pad => rfl
          | none =>
            simp only [Dist.uniformBitVec, Dist.map_map]
            rfl
    | inr x =>
      simp only [OracleReduction.apply, ddhToHashedElGamalROMRed, ddhRealOracle,
        hashedElGamalEagerReal, romStep, ReductionComp.get, ReductionComp.set,
        ReductionComp.sample, Comp.query, Comp.bind, OracleReduction.evalReduction]
      cases RFTable.lookup tbl x with
      | some y => rfl
      | none =>
        simp only [Dist.uniformBitVec, Dist.map_map]
        rfl

/-- Hop 4: `ddhToHashedElGamalROMRed ◇ ddhIdealOracle ≈ hashedElGamalEagerIdeal`. -/
private theorem hashedElGamal_redIdeal_obsEq_eager (G : Type) [grp : FiniteCyclicGroup G]
    [DecidableEq G] (n : Nat) :
    ObsEq ((ddhToHashedElGamalROMRed (Op := Op) G n).apply evalOp (ddhIdealOracle G))
      (hashedElGamalEagerIdeal G n) := by
  obs_eq_by_abstraction (fun st : (Bool × RFTable G (BitVec n)) × (G × G × G) =>
    (st.2.1, if st.1.1 then none else some (st.2.2.1, st.2.2.2), st.1.2))
  refine ⟨?_, ?_⟩
  · simp only [OracleReduction.apply, ddhToHashedElGamalROMRed, ddhIdealOracle,
      hashedElGamalEagerIdeal, OracleReduction.evalAdversaryState, Dist.map, Dist.bind_assoc,
      Dist.pure_bind, Bool.false_eq_true, ↓reduceIte]
  · intro q ⟨⟨used, tbl⟩, ⟨ga, gb, gz⟩⟩
    cases q with
    | inl q₁ =>
      cases q₁ with
      | inl u => cases u; rfl
      | inr m =>
        cases used with
        | true => rfl
        | false =>
          simp only [OracleReduction.apply, ddhToHashedElGamalROMRed, ddhIdealOracle,
            hashedElGamalEagerIdeal, romStep, ReductionComp.get, ReductionComp.set,
            ReductionComp.query, ReductionComp.sample, Comp.query, Comp.bind,
            OracleReduction.evalReduction, Dist.pure_bind, Bool.false_eq_true, ↓reduceIte]
          cases RFTable.lookup tbl gz with
          | some pad => rfl
          | none =>
            simp only [Dist.uniformBitVec, Dist.map_map]
            rfl
    | inr x =>
      simp only [OracleReduction.apply, ddhToHashedElGamalROMRed, ddhIdealOracle,
        hashedElGamalEagerIdeal, romStep, ReductionComp.get, ReductionComp.set,
        ReductionComp.sample, Comp.query, Comp.bind, OracleReduction.evalReduction]
      cases RFTable.lookup tbl x with
      | some y => rfl
      | none =>
        simp only [Dist.uniformBitVec, Dist.map_map]
        rfl

/-! ### Information-Theoretic ROM Hop: `hashedElGamalEagerIdeal ≈_{q / |G|} hashedElGamalROMIdeal` -/

/-- Helper: XORing a fixed `m : BitVec n` onto `Dist.uniformBitVec n` preserves uniformity. -/
private theorem uniformBitVec_map_xor (n : Nat) (m : BitVec n) :
    (Dist.uniformBitVec n).map (fun pad => m ^^^ pad) = Dist.uniformBitVec n := by
  rw [Dist.uniformBitVec, Dist.map_map]
  have hEq : (fun i : Fin (2 ^ n) => m ^^^ BitVec.ofFin i) =
      fun i => BitVec.ofFin (m ^^^ BitVec.ofFin i).toFin := by
    funext i; exact (BitVec.ofFin_toFin _).symm
  rw [hEq, ← Dist.map_map]
  congr 1
  apply Dist.uniformFin_map_bijective (Nat.two_pow_pos n)
  · intro i j hij
    have h1 := congrArg BitVec.ofFin hij
    simp only [BitVec.ofFin_toFin] at h1
    have h2 : BitVec.ofFin i = BitVec.ofFin j := by
      have := congrArg (fun x => m ^^^ x) h1
      simpa [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] using this
    have := congrArg BitVec.toFin h2
    simpa using this
  · intro j
    refine ⟨(m ^^^ BitVec.ofFin j).toFin, ?_⟩
    have h1 : m ^^^ BitVec.ofFin (m ^^^ BitVec.ofFin j).toFin = BitVec.ofFin j := by
      rw [BitVec.ofFin_toFin, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    have h2 := congrArg BitVec.toFin h1
    simpa using h2

/-- Helper: `Dist.uniformFin |G|` hits a single target `x : G` under `g^·` with probability `1 / |G|`. -/
private theorem uniformFin_pow_eq_prob {G : Type} [grp : FiniteCyclicGroup G] [DecidableEq G]
    (x : G) :
    (Dist.uniformFin grp.order grp.order_pos).expect
      (fun c : Fin grp.order => if grp.pow grp.gen c.val = x then (1 : Rat) else 0) =
    (1 : Rat) / (grp.order : Rat) := by
  rw [Dist.expect_uniformFin]
  have hsum : sumRat ((List.finRange grp.order).map fun c : Fin grp.order =>
      if grp.pow grp.gen c.val = x then (1 : Rat) else 0) = 1 := by
    have hgen : ∀ (l : List (Fin grp.order)), l.Nodup → grp.log x ∈ l →
        sumRat (l.map fun c : Fin grp.order =>
          if grp.pow grp.gen c.val = x then (1 : Rat) else 0) = 1 := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons a as ih =>
        rcases List.nodup_cons.mp hnd with ⟨hanot, hndas⟩
        simp only [List.map_cons, sumRat_cons]
        by_cases ha : grp.pow grp.gen a.val = x
        · have hax : a = grp.log x := by
            have := congrArg grp.log ha
            rwa [grp.log_pow_gen] at this
          subst hax
          have hz : sumRat (as.map fun c : Fin grp.order =>
              if grp.pow grp.gen c.val = x then (1 : Rat) else 0) = 0 := by
            have h0 : (as.map fun c : Fin grp.order =>
                if grp.pow grp.gen c.val = x then (1 : Rat) else 0) = as.map fun _ => 0 := by
              apply List.map_congr_left
              intro c hc
              have hne : grp.pow grp.gen c.val ≠ x := by
                intro heq
                have hcEq : c = grp.log x := by
                  have := congrArg grp.log heq
                  rwa [grp.log_pow_gen] at this
                exact hanot (hcEq ▸ hc)
              simp [hne]
            rw [h0, sumRat_map_const]; grind
          rw [hz]; simp only [ha, ↓reduceIte]; grind
        · have hmemas : grp.log x ∈ as := by
            rcases List.mem_cons.mp hmem with h | h
            · subst h; exact absurd (grp.pow_gen_log x) ha
            · exact h
          simp only [ha, ↓reduceIte, ih hndas hmemas]; grind
    exact hgen (List.finRange grp.order) (List.nodup_finRange grp.order) (List.mem_finRange _)
  rw [hsum]

/-- Joint state for the `BadEventCoupling` between `hashedElGamalEagerIdeal` and
`hashedElGamalROMIdeal` (with pre-sampled unused `gb, gc`). -/
private structure HashedElGamalJoint (G : Type) (n : Nat) where
  pk      : G
  chal    : Option (G × G)
  gc      : G
  tblReal : RFTable G (BitVec n)
  tblIdl  : RFTable G (BitVec n)
  bad     : Bool

/-- Ideal Hashed ElGamal oracle augmented with an unused pre-sampled `(gb, gc)` pair. -/
private def hashedElGamalIdealAug (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    OracleImpl (HashedElGamalROMSpec G n) where
  stateType := G × Option G × G × RFTable G (BitVec n)
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
    (Dist.uniformFin grp.order grp.order_pos).map fun c =>
      (grp.pow grp.gen a.val, some (grp.pow grp.gen b.val), grp.pow grp.gen c.val, [])
  queries q st :=
    match q with
    | .inl (.inl ()) => Dist.pure (st.1, st)
    | .inl (.inr _) =>
      match st.2.1 with
      | none => Dist.pure (none, st)
      | some gb =>
        (Dist.uniformBitVec n).map fun u => (some (gb, u), (st.1, none, st.2.2.1, st.2.2.2))
    | .inr x =>
      (romStep n x st.2.2.2).map fun (y, tbl') => (y, (st.1, st.2.1, st.2.2.1, tbl'))

/-- Hop 6: `hashedElGamalROMIdeal ≈ hashedElGamalIdealAug` (adding/clearing unused eager `b, c`). -/
private theorem hashedElGamal_ideal_obsEq_aug (G : Type) [grp : FiniteCyclicGroup G]
    [DecidableEq G] (n : Nat) :
    ObsEq (hashedElGamalROMIdeal G n) (hashedElGamalIdealAug G n) := by
  obs_eq_by_rand_abstraction (fun st : G × Bool × RFTable G (BitVec n) =>
    if st.2.1 then
      (Dist.uniformFin grp.order grp.order_pos).map fun c =>
        (st.1, none, grp.pow grp.gen c.val, st.2.2)
    else
      (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
      (Dist.uniformFin grp.order grp.order_pos).map fun c =>
        (st.1, some (grp.pow grp.gen b.val), grp.pow grp.gen c.val, st.2.2))
  refine ⟨?_, ?_⟩
  · simp only [hashedElGamalROMIdeal, hashedElGamalIdealAug, Dist.bind_map, Bool.false_eq_true, ↓reduceIte]
  · intro q ⟨pk, used, tbl⟩
    cases q with
    | inl q₁ =>
      cases q₁ with
      | inl u =>
        cases u
        cases used <;> simp [hashedElGamalROMIdeal, hashedElGamalIdealAug, bindSecond,
          Dist.pure_bind, Dist.map]
      | inr m =>
        cases used with
        | true =>
          simp [hashedElGamalROMIdeal, hashedElGamalIdealAug, bindSecond, Dist.pure_bind, Dist.map]
        | false =>
          simp only [hashedElGamalROMIdeal, hashedElGamalIdealAug, bindSecond,
            Bool.false_eq_true, ↓reduceIte, Dist.bind_map, Dist.bind_assoc, Dist.map_map]
          apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
          funext b
          simp only [Dist.map]
          rw [Dist.bind_comm]
    | inr x =>
      cases used with
      | true =>
        simp only [hashedElGamalROMIdeal, hashedElGamalIdealAug, Dist.map, Dist.bind_assoc,
          Dist.pure_bind, bindSecond, ↓reduceIte]
        rw [Dist.bind_comm]
      | false =>
        simp only [hashedElGamalROMIdeal, hashedElGamalIdealAug, Dist.map, Dist.bind_assoc,
          Dist.pure_bind, bindSecond, Bool.false_eq_true, ↓reduceIte]
        rw [Dist.bind_comm]
        apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
        funext b
        rw [Dist.bind_comm]

/-- Joint transition function for the Hashed ElGamal ROM `BadEventCoupling`. -/
private def hashedElGamalStep (G : Type) [DecidableEq G] (n : Nat)
    (query : (Unit ⊕ BitVec n) ⊕ G) (st : HashedElGamalJoint G n) :
    Dist (HashedElGamalROMSpec G n query × HashedElGamalROMSpec G n query × HashedElGamalJoint G n) :=
  match query with
  | .inl (.inl ()) => Dist.pure (st.pk, st.pk, st)
  | .inl (.inr m) =>
    match st.chal with
    | none => Dist.pure (none, none, st)
    | some (gb, gz) =>
      match RFTable.lookup st.tblReal gz with
      | some pad =>
        (Dist.uniformBitVec n).map fun u =>
          (some (gb, m ^^^ pad), some (gb, u), { st with chal := none, bad := true })
      | none =>
        (Dist.uniformBitVec n).map fun u =>
          let pad := m ^^^ u
          (some (gb, u), some (gb, u),
            { st with chal := none, tblReal := (gz, pad) :: st.tblReal })
  | .inr x =>
    if x = st.gc then
      (romStep n x st.tblReal).bind fun (y₁, tr') =>
      (romStep n x st.tblIdl).map fun (y₂, ti') =>
        (y₁, y₂, { st with tblReal := tr', tblIdl := ti', bad := true })
    else
      match RFTable.lookup st.tblIdl x with
      | some y₂ =>
        (romStep n x st.tblReal).map fun (y₁, tr') =>
          (y₁, y₂, { st with tblReal := tr', bad := st.bad || decide (y₁ ≠ y₂) })
      | none =>
        match RFTable.lookup st.tblReal x with
        | some y₁ =>
          (Dist.uniformBitVec n).map fun y₂ =>
            (y₁, y₂, { st with tblIdl := (x, y₂) :: st.tblIdl, bad := true })
        | none =>
          (Dist.uniformBitVec n).map fun y =>
            (y, y, { st with tblReal := (x, y) :: st.tblReal, tblIdl := (x, y) :: st.tblIdl })

/-- Helper: extract a decidable property on elements in the support of a `Dist`. -/
private theorem inSupport_prop {α : Type} {a : α} {d : Dist α} (P : α → Prop) [DecidablePred P]
    (hs : Dist.inSupport a d) (h : d.expect (fun x => if P x then (0 : Rat) else 1) = 0) : P a := by
  have hz := hs (fun x => if P x then (0 : Rat) else 1)
    (fun x => by by_cases hx : P x <;> simp only [hx, ↓reduceIte] <;> decide) h
  by_cases ha : P a
  · exact ha
  · simp only [ha, ↓reduceIte] at hz; grind

/-- `BadEventCoupling` between `hashedElGamalEagerIdeal` and `hashedElGamalIdealAug`. -/
private def hashedElGamalCoupling (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n : Nat) :
    BadEventCoupling (hashedElGamalEagerIdeal G n) (hashedElGamalIdealAug G n) where
  jointState := HashedElGamalJoint G n
  bad := fun st => st.bad
  proj₁ := fun st => (st.pk, st.chal, st.tblReal)
  proj₂ := fun st => (st.pk, st.chal.map Prod.fst, st.gc, st.tblIdl)
  init :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).bind fun b =>
    (Dist.uniformFin grp.order grp.order_pos).map fun c =>
      { pk := grp.pow grp.gen a.val
        chal := some (grp.pow grp.gen b.val, grp.pow grp.gen c.val)
        gc := grp.pow grp.gen c.val
        tblReal := []
        tblIdl := []
        bad := false }
  init_proj₁ := by
    simp only [hashedElGamalEagerIdeal, Dist.map_bind, Dist.map_map]
  init_proj₂ := by
    simp only [hashedElGamalIdealAug, Dist.map_bind, Dist.map_map, Option.map_some]
  init_clean := fun s hs =>
    inSupport_prop (fun x : HashedElGamalJoint G n => x.bad = false) hs (by
      simp only [Dist.expect_bind, Dist.expect_map, ↓reduceIte, Dist.expect_const])
  step := hashedElGamalStep G n
  step_proj₁ := fun query st => by
    rcases st with ⟨pk, chal, gc, tblReal, tblIdl, bad⟩
    cases query with
    | inl q₁ =>
      cases q₁ with
      | inl u => cases u; rfl
      | inr m =>
        dsimp only [hashedElGamalStep, hashedElGamalEagerIdeal, romStep]
        cases chal with
        | none => simp only [Dist.map_pure]
        | some p =>
          rcases p with ⟨gb, gz⟩
          cases hlk : RFTable.lookup tblReal gz with
          | some pad =>
            simp only [hlk, Dist.map_map, Dist.map_pure]
            exact dist_map_const (Dist.uniformBitVec n) (some (gb, m ^^^ pad), (pk, none, tblReal))
          | none =>
            have h1 : Dist.map (fun u : BitVec n =>
                  (some (gb, u), (pk, (none : Option (G × G)), (gz, m ^^^ u) :: tblReal)))
                (Dist.uniformBitVec n) =
                Dist.map (fun pad : BitVec n =>
                  (some (gb, m ^^^ pad), (pk, (none : Option (G × G)), (gz, pad) :: tblReal)))
                (Dist.map (fun u : BitVec n => m ^^^ u) (Dist.uniformBitVec n)) := by
              rw [Dist.map_map]
              congr 1; funext u
              simp [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
            simp only [hlk, Dist.map_map]
            exact h1.trans (congrArg (Dist.map _) (uniformBitVec_map_xor n m))
    | inr x =>
      dsimp only [hashedElGamalStep, hashedElGamalEagerIdeal]
      by_cases hx : x = gc
      · simp only [hx, ↓reduceIte, Dist.map_bind]
        have hconst : ∀ p : BitVec n × RFTable G (BitVec n),
            ((romStep n gc tblIdl).map fun q => (p.1, (pk, chal, p.2))) =
            Dist.pure (p.1, (pk, chal, p.2)) :=
          fun p => dist_map_const _ _
        simp only [Dist.map_map, hconst]
        rfl
      · simp only [hx, ↓reduceIte]
        cases RFTable.lookup tblIdl x with
        | some y₂ => simp only [Dist.map_map]
        | none =>
          dsimp only [romStep]
          cases RFTable.lookup tblReal x with
          | some y₁ =>
            simp only [Dist.map_map, Dist.map_pure]
            exact dist_map_const (Dist.uniformBitVec n) (y₁, (pk, chal, tblReal))
          | none => simp only [Dist.map_map]
  step_proj₂ := fun query st => by
    rcases st with ⟨pk, chal, gc, tblReal, tblIdl, bad⟩
    cases query with
    | inl q₁ =>
      cases q₁ with
      | inl u => cases u; rfl
      | inr m =>
        dsimp only [hashedElGamalStep, hashedElGamalIdealAug]
        cases chal with
        | none => simp only [Option.map_none, Dist.map_pure]
        | some p =>
          rcases p with ⟨gb, gz⟩
          cases hlk : RFTable.lookup tblReal gz <;> simp only [hlk, Option.map_some, Option.map_none, Dist.map_map]
    | inr x =>
      dsimp only [hashedElGamalStep, hashedElGamalIdealAug]
      by_cases hx : x = gc
      · simp only [hx, ↓reduceIte, Dist.map_bind, Dist.map_map]
        exact Dist.bind_const _ _
      · simp only [hx, ↓reduceIte, romStep]
        cases RFTable.lookup tblIdl x with
        | some y₂ =>
          simp only [Dist.map_map, Dist.map_pure]
          exact dist_map_const _ _
        | none =>
          cases RFTable.lookup tblReal x <;> simp only [Dist.map_map]
  bad_mono := fun query st t hbad hsupp => by
    apply inSupport_prop (fun x => x.2.2.bad = true) hsupp
    cases query with
    | inl q₁ =>
      cases q₁ with
      | inl u => cases u; simp [hashedElGamalStep, hbad]
      | inr m =>
        dsimp only [hashedElGamalStep]
        cases st.chal with
        | none => simp [hbad]
        | some p =>
          cases hlk : RFTable.lookup st.tblReal p.2 <;> simp [hlk, hbad]
    | inr x =>
      dsimp only [hashedElGamalStep]
      by_cases hx : x = st.gc
      · simp [hx, Dist.expect_bind, Dist.expect_map, Dist.expect_const]
      · simp only [hx, ↓reduceIte]
        cases RFTable.lookup st.tblIdl x with
        | some y₂ => simp [hbad]
        | none =>
          cases RFTable.lookup st.tblReal x <;> simp [hbad]
  identical_until_bad := fun query st t _ hsupp hnb => by
    have hcond : t.2.2.bad = false → t.1 = t.2.1 := by
      cases query with
      | inl q₁ =>
        cases q₁ with
        | inl u =>
          cases u
          exact inSupport_prop (fun x => x.2.2.bad = false → x.1 = x.2.1) hsupp (by simp [hashedElGamalStep])
        | inr m =>
          exact inSupport_prop (fun x => x.2.2.bad = false → x.1 = x.2.1) hsupp (by
            dsimp only [hashedElGamalStep]
            cases st.chal with
            | none => simp
            | some p =>
              cases hlk : RFTable.lookup st.tblReal p.2 <;> simp [hlk])
      | inr x =>
        exact inSupport_prop (fun x => x.2.2.bad = false → x.1 = x.2.1) hsupp (by
          dsimp only [hashedElGamalStep]
          by_cases hx : x = st.gc
          · simp [hx, Dist.expect_bind, Dist.expect_map, Dist.expect_const]
          · simp only [hx, ↓reduceIte]
            cases RFTable.lookup st.tblIdl x with
            | some y₂ =>
              rw [Dist.expect_map]
              have hzero : (fun p : BitVec n × RFTable G (BitVec n) =>
                  if (st.bad || decide (p.1 ≠ y₂)) = false → p.1 = y₂ then (0 : Rat) else 1) =
                  fun _ => 0 := by
                funext ⟨y₁, tr'⟩
                by_cases heq : y₁ = y₂
                · simp [heq]
                · simp [heq]
              rw [hzero, Dist.expect_const]
            | none =>
              cases RFTable.lookup st.tblReal x <;> simp)
    exact hcond hnb

/-- Helper: indicator of a disjunction is bounded by the sum of indicators. -/
private theorem rat_ite_or_le (b₁ b₂ : Bool) :
    (if (b₁ || b₂) = true then (1 : Rat) else 0) ≤
    (if b₁ = true then (1 : Rat) else 0) + (if b₂ = true then (1 : Rat) else 0) := by
  cases b₁ <;> cases b₂ <;> simp only [Bool.true_or, Bool.false_or, Bool.false_eq_true, ↓reduceIte] <;> grind

/-- Hop 5 (Information-Theoretic ROM Hop):
`ObsClose (hashedElGamalEagerIdeal G n) (hashedElGamalIdealAug G n) (.ofNat q) (q / |G|)`
via `BadEventCoupling` where `bad` triggers iff the adversary ever queries `H(g^c)`! -/
private theorem hashedElGamal_eagerIdeal_obsClose_aug (G : Type) [grp : FiniteCyclicGroup G]
    [DecidableEq G] (n q : Nat) :
    ObsClose (hashedElGamalEagerIdeal G n) (hashedElGamalIdealAug G n)
      (.ofNat q) ((q : Rat) / (grp.order : Rat)) := by
  let C := hashedElGamalCoupling G n
  -- Helper: `RFTable.lookup` ignores an inserted entry `(gc, pad)` at any key `x ≠ gc`.
  have hlookup_ins_ne : ∀ (pre suf : RFTable G (BitVec n)) (gc x : G) (pad : BitVec n),
      x ≠ gc →
      RFTable.lookup (pre ++ (gc, pad) :: suf) x = RFTable.lookup (pre ++ suf) x := by
    intro pre suf gc x pad hne
    induction pre with
    | nil =>
      simp only [List.nil_append, RFTable.lookup, hne, ↓reduceIte]
    | cons kv rest ih =>
      simp only [List.cons_append, RFTable.lookup, ih]
  -- Helper: `probEvent ≤ 1`.
  have hprob_le_one : ∀ {α : Type} (d : Dist α) (P : α → Bool), Dist.probEvent d P ≤ 1 := by
    intro α d P
    rw [Dist.probEvent]
    have hle := Dist.expect_mono d (fun a => if P a = true then (1 : Rat) else 0) (fun _ => 1)
      (fun a => by cases P a <;> decide)
    rwa [Dist.expect_const] at hle
  -- Now bound `C.probBad evalOp' D ≤ q / |G|`!
  have hprobBad : ∀ {OpI' : Type} {Op' : OracleSpec OpI'} (evalOp' : OpEval Op')
      (D : AdversaryComp Op' (HashedElGamalROMSpec G n) Bool),
      AdversaryQueryLe (.ofNat q) D →
      C.probBad evalOp' D ≤ (q : Rat) / (grp.order : Rat) := by
    intro OpI' Op' evalOp' D hD
    let mkState : G → (G × RFTable G (BitVec n)) ⊕ (RFTable G (BitVec n) × BitVec n × RFTable G (BitVec n)) →
        Fin grp.order → HashedElGamalJoint G n :=
      fun pk mode c =>
        let gc := grp.pow grp.gen c.val
        match mode with
        | .inl (gb, tblI) =>
          { pk := pk, chal := some (gb, gc), gc := gc,
            tblReal := tblI, tblIdl := tblI, bad := (RFTable.lookup tblI gc).isSome }
        | .inr (pre, pad, suf) =>
          let tblI := pre ++ suf
          { pk := pk, chal := none, gc := gc,
            tblReal := pre ++ (gc, pad) :: suf, tblIdl := tblI, bad := (RFTable.lookup tblI gc).isSome }
    let modeTbl : (G × RFTable G (BitVec n)) ⊕ (RFTable G (BitVec n) × BitVec n × RFTable G (BitVec n)) →
        RFTable G (BitVec n) :=
      fun
        | .inl (_, tblI) => tblI
        | .inr (pre, _, suf) => pre ++ suf
    have hcore : ∀ (m : Nat) (D' : AdversaryComp Op' (HashedElGamalROMSpec G n) Bool),
        AdversaryQueryLe (.ofNat m) D' →
        ∀ (pk : G) (mode : (G × RFTable G (BitVec n)) ⊕ (RFTable G (BitVec n) × BitVec n × RFTable G (BitVec n))),
        (Dist.uniformFin grp.order grp.order_pos).expect (fun c : Fin grp.order =>
          Dist.probEvent (C.runJointLeft evalOp' D' (mkState pk mode c)) (fun p => C.bad p.2)) ≤
        ((Dist.uniformFin grp.order grp.order_pos).expect fun c : Fin grp.order =>
          if (RFTable.lookup (modeTbl mode) (grp.pow grp.gen c.val)).isSome then (1 : Rat) else 0) +
        (m : Rat) / (grp.order : Rat) := by
      intro m
      induction m with
      | zero =>
        intro D' hD' pk mode
        induction D' with
        | pure b =>
          have hEq : (fun c : Fin grp.order =>
                Dist.probEvent (C.runJointLeft evalOp' (Comp.pure b) (mkState pk mode c)) (fun p => C.bad p.2)) =
              (fun c : Fin grp.order =>
                if (RFTable.lookup (modeTbl mode) (grp.pow grp.gen c.val)).isSome = true then (1 : Rat) else 0) := by
            funext c
            cases mode with
            | inl p => rcases p with ⟨gb, tblI⟩; rfl
            | inr p => rcases p with ⟨pre, pad, suf⟩; rfl
          rw [hEq]
          have h0 : ((0 : Nat) : Rat) / (grp.order : Rat) = 0 := by rw [Rat.div_def]; grind
          rw [h0]; grind
        | call i k ih =>
          cases i with
          | oracle _ => exact False.elim (Comp.QueryLe.no_call_zero rfl hD')
          | op p => exact ih (evalOp' p) (Comp.QueryLe.inv_call_false rfl hD' (evalOp' p))
          | rand rd =>
            simp only [BadEventCoupling.runJointLeft, Dist.probEvent, Dist.expect_bind]
            rw [Dist.expect_bind_comm]
            have hle := fun x : RandSpec rd => ih x (Comp.QueryLe.inv_call_false rfl hD' x)
            have hm := Dist.expect_mono (RandSpec.toDist rd) _ _ hle
            rwa [Dist.expect_const] at hm
      | succ m' ihm =>
        intro D' hD' pk mode
        have hm_le : ((m' : Nat) : Rat) / (grp.order : Rat) ≤ ((m' + 1 : Nat) : Rat) / (grp.order : Rat) := by
          rw [Rat.div_def, Rat.div_def]
          have hinv := rat_inv_nonneg (rat_natCast_nonneg grp.order)
          have hd := Rat.mul_nonneg (show 0 ≤ ((m' + 1 : Nat) : Rat) - (m' : Rat) by grind) hinv
          grind
        induction D' with
        | pure b =>
          have hEq : (fun c : Fin grp.order =>
                Dist.probEvent (C.runJointLeft evalOp' (Comp.pure b) (mkState pk mode c)) (fun p => C.bad p.2)) =
              (fun c : Fin grp.order =>
                if (RFTable.lookup (modeTbl mode) (grp.pow grp.gen c.val)).isSome = true then (1 : Rat) else 0) := by
            funext c
            cases mode with
            | inl p => rcases p with ⟨gb, tblI⟩; rfl
            | inr p => rcases p with ⟨pre, pad, suf⟩; rfl
          rw [hEq]
          have hnn := rat_div_nonneg (rat_natCast_nonneg (m' + 1)) (rat_natCast_nonneg grp.order)
          grind
        | call i k ih =>
          cases i with
          | op p => exact ih (evalOp' p) (Comp.QueryLe.inv_call_false rfl hD' (evalOp' p))
          | rand rd =>
            simp only [BadEventCoupling.runJointLeft, Dist.probEvent, Dist.expect_bind]
            rw [Dist.expect_bind_comm]
            have hle := fun x : RandSpec rd => ih x (Comp.QueryLe.inv_call_false rfl hD' x)
            have hm := Dist.expect_mono (RandSpec.toDist rd) _ _ hle
            rwa [Dist.expect_const] at hm
          | oracle query =>
            cases query with
            | inl q₁ =>
              cases q₁ with
              | inl u =>
                cases u
                have hih := ihm (k pk) (Comp.QueryLe.inv_call_true rfl hD' pk) pk mode
                have hEq : (fun c : Fin grp.order =>
                      Dist.probEvent (C.runJointLeft evalOp'
                        (Comp.call (.oracle (.inl (.inl ()))) k) (mkState pk mode c))
                        (fun p => C.bad p.2)) =
                    (fun c : Fin grp.order =>
                      Dist.probEvent (C.runJointLeft evalOp' (k pk) (mkState pk mode c))
                        (fun p => C.bad p.2)) := by
                  funext c
                  cases mode with
                  | inl p => rcases p with ⟨gb, tblI⟩; simp [BadEventCoupling.runJointLeft, C, hashedElGamalCoupling, hashedElGamalStep, mkState, Dist.pure_bind]
                  | inr p => rcases p with ⟨pre, pad, suf⟩; simp [BadEventCoupling.runJointLeft, C, hashedElGamalCoupling, hashedElGamalStep, mkState, Dist.pure_bind]
                rw [hEq]
                grind
              | inr msg =>
                cases mode with
                | inr p =>
                  rcases p with ⟨pre, pad, suf⟩
                  have hih := ihm (k none) (Comp.QueryLe.inv_call_true rfl hD' none) pk (.inr (pre, pad, suf))
                  have hEq : (fun c : Fin grp.order =>
                        Dist.probEvent (C.runJointLeft evalOp'
                          (Comp.call (.oracle (.inl (.inr msg))) k) (mkState pk (.inr (pre, pad, suf)) c))
                          (fun p => C.bad p.2)) =
                      (fun c : Fin grp.order =>
                        Dist.probEvent (C.runJointLeft evalOp' (k none) (mkState pk (.inr (pre, pad, suf)) c))
                          (fun p => C.bad p.2)) := by
                    funext c
                    simp [BadEventCoupling.runJointLeft, C, hashedElGamalCoupling, hashedElGamalStep, mkState, Dist.pure_bind]
                  rw [hEq]
                  grind
                | inl p =>
                  rcases p with ⟨gb, tblI⟩
                  have hpt : ∀ c : Fin grp.order,
                      Dist.probEvent (C.runJointLeft evalOp'
                        (Comp.call (.oracle (.inl (.inr msg))) k) (mkState pk (.inl (gb, tblI)) c))
                        (fun p => C.bad p.2) ≤
                      (Dist.uniformBitVec n).expect (fun u =>
                        Dist.probEvent (C.runJointLeft evalOp'
                          (k (some (gb, u))) (mkState pk (.inr ([], msg ^^^ u, tblI)) c))
                          (fun p => C.bad p.2)) := by
                    intro c
                    cases hlk : RFTable.lookup tblI (grp.pow grp.gen c.val) with
                    | some pad =>
                      have h1 : (Dist.uniformBitVec n).expect (fun u =>
                            Dist.probEvent (C.runJointLeft evalOp'
                              (k (some (gb, u))) (mkState pk (.inr ([], msg ^^^ u, tblI)) c))
                              (fun p => C.bad p.2)) = 1 := by
                        have hfun : (fun u => Dist.probEvent (C.runJointLeft evalOp'
                              (k (some (gb, u))) (mkState pk (.inr ([], msg ^^^ u, tblI)) c))
                              (fun p => C.bad p.2)) = fun _ => (1 : Rat) := by
                          funext u
                          exact C.probBad_of_bad evalOp' (k (some (gb, u))) _ (by simp [C, hashedElGamalCoupling, mkState, hlk])
                        exact (congrArg (Dist.expect (Dist.uniformBitVec n)) hfun).trans (Dist.expect_const _ _)
                      rw [h1]
                      exact hprob_le_one _ _
                    | none =>
                      have heq : Dist.probEvent (C.runJointLeft evalOp'
                            (Comp.call (.oracle (.inl (.inr msg))) k) (mkState pk (.inl (gb, tblI)) c))
                            (fun p => C.bad p.2) =
                          (Dist.uniformBitVec n).expect (fun u =>
                            Dist.probEvent (C.runJointLeft evalOp'
                              (k (some (gb, u))) (mkState pk (.inr ([], msg ^^^ u, tblI)) c))
                              (fun p => C.bad p.2)) := by
                        dsimp only [BadEventCoupling.runJointLeft]
                        have hst : C.step (.inl (.inr msg)) (mkState pk (.inl (gb, tblI)) c) =
                            (Dist.uniformBitVec n).map fun u =>
                              (some (gb, u), some (gb, u), mkState pk (.inr ([], msg ^^^ u, tblI)) c) := by
                          dsimp only [C, hashedElGamalCoupling, hashedElGamalStep, mkState]
                          simp only [hlk, List.nil_append]
                        dsimp only [Dist.probEvent]
                        rw [hst]
                        dsimp only [Dist.bind, Dist.map]
                        rfl
                      rw [heq]
                      exact Rat.le_refl
                  have hstep := Dist.expect_mono (Dist.uniformFin grp.order grp.order_pos) _ _ hpt
                  rw [Dist.expect_bind_comm] at hstep
                  have hih_u : ∀ u : BitVec n,
                      (Dist.uniformFin grp.order grp.order_pos).expect (fun c =>
                        Dist.probEvent (C.runJointLeft evalOp'
                          (k (some (gb, u))) (mkState pk (.inr ([], msg ^^^ u, tblI)) c))
                          (fun p => C.bad p.2)) ≤
                      ((Dist.uniformFin grp.order grp.order_pos).expect fun c : Fin grp.order =>
                        if (RFTable.lookup tblI (grp.pow grp.gen c.val)).isSome then (1 : Rat) else 0) +
                      (m' : Rat) / (grp.order : Rat) := by
                    intro u
                    simpa [modeTbl] using
                      ihm (k (some (gb, u))) (Comp.QueryLe.inv_call_true rfl hD' (some (gb, u)))
                        pk (.inr ([], msg ^^^ u, tblI))
                  have hbound := Dist.expect_mono (Dist.uniformBitVec n) _ _ hih_u
                  rw [Dist.expect_const] at hbound
                  simp only [modeTbl]
                  grind
            | inr x =>
              cases hlk : RFTable.lookup (modeTbl mode) x with
              | some y =>
                have hpt : ∀ c : Fin grp.order,
                    Dist.probEvent (C.runJointLeft evalOp'
                      (Comp.call (.oracle (.inr x)) k) (mkState pk mode c))
                      (fun p => C.bad p.2) ≤
                    Dist.probEvent (C.runJointLeft evalOp' (k y) (mkState pk mode c))
                      (fun p => C.bad p.2) := by
                  intro c
                  by_cases hxc : x = grp.pow grp.gen c.val
                  · have hbad : C.bad (mkState pk mode c) = true := by
                      cases mode with
                      | inl p => rcases p with ⟨gb, tblI⟩; simp [C, hashedElGamalCoupling, mkState, modeTbl, ← hxc, hlk] at *
                      | inr p => rcases p with ⟨pre, pad, suf⟩; simp [C, hashedElGamalCoupling, mkState, modeTbl, ← hxc, hlk] at *
                    rw [C.probBad_of_bad evalOp' (k y) (mkState pk mode c) hbad]
                    exact hprob_le_one _ _
                  · have hlkReal : RFTable.lookup (mkState pk mode c).tblReal x = some y := by
                      cases mode with
                      | inl p => rcases p with ⟨gb, tblI⟩; exact hlk
                      | inr p =>
                        rcases p with ⟨pre, pad, suf⟩
                        dsimp only [mkState]
                        rw [hlookup_ins_ne pre suf (grp.pow grp.gen c.val) x pad hxc]
                        exact hlk
                    have hlkIdl : RFTable.lookup (mkState pk mode c).tblIdl x = some y := by
                      cases mode with
                      | inl p => rcases p with ⟨gb, tblI⟩; exact hlk
                      | inr p => rcases p with ⟨pre, pad, suf⟩; exact hlk
                    have hgc : (mkState pk mode c).gc = grp.pow grp.gen c.val := by
                      cases mode <;> rfl
                    have hst : C.step (.inr x) (mkState pk mode c) =
                        Dist.pure (y, y, mkState pk mode c) := by
                      dsimp only [C, hashedElGamalCoupling, hashedElGamalStep]
                      rw [hgc]
                      simp only [hxc, ↓reduceIte, hlkIdl, romStep, hlkReal, Dist.map_pure,
                        ne_eq, not_true_eq_false, decide_false, Bool.or_false]
                      rw [← hgc]
                    dsimp only [BadEventCoupling.runJointLeft]
                    rw [hst]
                    dsimp only [Dist.bind, Dist.pure]
                    exact Rat.le_refl
                have hstep := Dist.expect_mono (Dist.uniformFin grp.order grp.order_pos) _ _ hpt
                have hih := ihm (k y) (Comp.QueryLe.inv_call_true rfl hD' y) pk mode
                grind
              | none =>
                let nextMode : BitVec n →
                    (G × RFTable G (BitVec n)) ⊕ (RFTable G (BitVec n) × BitVec n × RFTable G (BitVec n)) :=
                  fun y =>
                    match mode with
                    | .inl (gb, tblI) => .inl (gb, (x, y) :: tblI)
                    | .inr (pre, pad, suf) => .inr ((x, y) :: pre, pad, suf)
                have hpt : ∀ c : Fin grp.order,
                    Dist.probEvent (C.runJointLeft evalOp'
                      (Comp.call (.oracle (.inr x)) k) (mkState pk mode c))
                      (fun p => C.bad p.2) ≤
                    (Dist.uniformBitVec n).expect (fun y =>
                      Dist.probEvent (C.runJointLeft evalOp' (k y) (mkState pk (nextMode y) c))
                        (fun p => C.bad p.2)) := by
                  intro c
                  by_cases hxc : x = grp.pow grp.gen c.val
                  · have h1 : (Dist.uniformBitVec n).expect (fun y =>
                          Dist.probEvent (C.runJointLeft evalOp' (k y) (mkState pk (nextMode y) c))
                            (fun p => C.bad p.2)) = 1 := by
                      have hfun : (fun y => Dist.probEvent (C.runJointLeft evalOp'
                            (k y) (mkState pk (nextMode y) c)) (fun p => C.bad p.2)) = fun _ => (1 : Rat) := by
                        funext y
                        apply C.probBad_of_bad evalOp' (k y)
                        cases mode with
                        | inl p => rcases p with ⟨gb, tblI⟩; simp [C, hashedElGamalCoupling, nextMode, mkState, ← hxc, RFTable.lookup]; rfl
                        | inr p => rcases p with ⟨pre, pad, suf⟩; simp [C, hashedElGamalCoupling, nextMode, mkState, ← hxc, RFTable.lookup]; rfl
                      exact (congrArg (Dist.expect (Dist.uniformBitVec n)) hfun).trans (Dist.expect_const _ _)
                    rw [h1]
                    exact hprob_le_one _ _
                  · have hlkReal : RFTable.lookup (mkState pk mode c).tblReal x = none := by
                      cases mode with
                      | inl p => rcases p with ⟨gb, tblI⟩; exact hlk
                      | inr p =>
                        rcases p with ⟨pre, pad, suf⟩
                        dsimp only [mkState]
                        rw [hlookup_ins_ne pre suf (grp.pow grp.gen c.val) x pad hxc]
                        exact hlk
                    have hlkIdl : RFTable.lookup (mkState pk mode c).tblIdl x = none := by
                      cases mode with
                      | inl p => rcases p with ⟨gb, tblI⟩; exact hlk
                      | inr p => rcases p with ⟨pre, pad, suf⟩; exact hlk
                    have hgc : (mkState pk mode c).gc = grp.pow grp.gen c.val := by
                      cases mode <;> rfl
                    have hst : C.step (.inr x) (mkState pk mode c) =
                        (Dist.uniformBitVec n).map fun y => (y, y, mkState pk (nextMode y) c) := by
                      dsimp only [C, hashedElGamalCoupling, hashedElGamalStep]
                      rw [hgc]
                      simp only [hxc, ↓reduceIte, hlkIdl, hlkReal]
                      congr 1; funext y
                      have hne' : grp.pow grp.gen c.val ≠ x := Ne.symm hxc
                      cases mode with
                      | inl p => rcases p with ⟨gb, tblI⟩; simp [nextMode, mkState, RFTable.lookup, hne']
                      | inr p => rcases p with ⟨pre, pad, suf⟩; simp [nextMode, mkState, RFTable.lookup, hne']
                    dsimp only [BadEventCoupling.runJointLeft, Dist.probEvent]
                    rw [hst]
                    dsimp only [Dist.expect_bind, Dist.expect_map, Dist.bind, Dist.map]
                    exact Rat.le_refl
                have hstep := Dist.expect_mono (Dist.uniformFin grp.order grp.order_pos) _ _ hpt
                rw [Dist.expect_bind_comm] at hstep
                have hih_y : ∀ y : BitVec n,
                    (Dist.uniformFin grp.order grp.order_pos).expect (fun c =>
                      Dist.probEvent (C.runJointLeft evalOp' (k y) (mkState pk (nextMode y) c))
                        (fun p => C.bad p.2)) ≤
                    ((Dist.uniformFin grp.order grp.order_pos).expect fun c : Fin grp.order =>
                      if (RFTable.lookup (modeTbl mode) (grp.pow grp.gen c.val)).isSome then (1 : Rat) else 0) +
                    ((m' + 1 : Nat) : Rat) / (grp.order : Rat) := by
                  intro y
                  have h1 := ihm (k y) (Comp.QueryLe.inv_call_true rfl hD' y) pk (nextMode y)
                  have hmt : modeTbl (nextMode y) = (x, y) :: modeTbl mode := by
                    cases mode with
                    | inl p => rcases p with ⟨gb, tblI⟩; rfl
                    | inr p => rcases p with ⟨pre, pad, suf⟩; rfl
                  rw [hmt] at h1
                  have hsplit : ∀ c : Fin grp.order,
                      (if (RFTable.lookup ((x, y) :: modeTbl mode) (grp.pow grp.gen c.val)).isSome then (1 : Rat) else 0) ≤
                      (if grp.pow grp.gen c.val = x then (1 : Rat) else 0) +
                      (if (RFTable.lookup (modeTbl mode) (grp.pow grp.gen c.val)).isSome then (1 : Rat) else 0) := by
                    intro c
                    by_cases hcx : grp.pow grp.gen c.val = x
                    · simp only [RFTable.lookup, hcx, ↓reduceIte, Option.isSome_some]
                      simpa [Bool.true_or] using rat_ite_or_le true (RFTable.lookup (modeTbl mode) x).isSome
                    · simp only [RFTable.lookup, hcx, ↓reduceIte]
                      simpa [Bool.false_or] using rat_ite_or_le false (RFTable.lookup (modeTbl mode) (grp.pow grp.gen c.val)).isSome
                  have hmon := Dist.expect_mono (Dist.uniformFin grp.order grp.order_pos) _ _ hsplit
                  rw [Dist.expect_add, uniformFin_pow_eq_prob x] at hmon
                  have hadd_div : (1 : Rat) / (grp.order : Rat) + (m' : Rat) / (grp.order : Rat) =
                      ((m' + 1 : Nat) : Rat) / (grp.order : Rat) := by
                    rw [Rat.div_def, Rat.div_def, Rat.div_def]; grind
                  grind
                have hbound := Dist.expect_mono (Dist.uniformBitVec n) _ _ hih_y
                rw [Dist.expect_const] at hbound
                grind
    -- Connect `C.probBad` to `hcore` with `mode = .inl (g^b, [])`!
    dsimp only [BadEventCoupling.probBad, C, hashedElGamalCoupling]
    simp only [Dist.probEvent, Dist.expect_bind, Dist.expect_map]
    have hOuter : ∀ a : Fin grp.order,
        (Dist.uniformFin grp.order grp.order_pos).expect (fun b =>
          (Dist.uniformFin grp.order grp.order_pos).expect (fun c =>
            (C.runJointLeft evalOp' D
              { pk := grp.pow grp.gen a.val
                chal := some (grp.pow grp.gen b.val, grp.pow grp.gen c.val)
                gc := grp.pow grp.gen c.val
                tblReal := []
                tblIdl := []
                bad := false }).expect fun p => if p.2.bad = true then (1 : Rat) else 0)) ≤
        (q : Rat) / (grp.order : Rat) := by
      intro a
      have hInner : ∀ b : Fin grp.order,
          (Dist.uniformFin grp.order grp.order_pos).expect (fun c =>
            (C.runJointLeft evalOp' D
              { pk := grp.pow grp.gen a.val
                chal := some (grp.pow grp.gen b.val, grp.pow grp.gen c.val)
                gc := grp.pow grp.gen c.val
                tblReal := []
                tblIdl := []
                bad := false }).expect fun p => if p.2.bad = true then (1 : Rat) else 0) ≤
          (q : Rat) / (grp.order : Rat) := by
        intro b
        have hc := hcore q D hD (grp.pow grp.gen a.val) (.inl (grp.pow grp.gen b.val, []))
        have hzero : ((Dist.uniformFin grp.order grp.order_pos).expect fun c : Fin grp.order =>
            if (RFTable.lookup (modeTbl (.inl (grp.pow grp.gen b.val, []))) (grp.pow grp.gen c.val)).isSome then (1 : Rat) else 0) = 0 := by
          simp only [modeTbl, RFTable.lookup, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Dist.expect_const]
        rw [hzero, Rat.zero_add] at hc
        exact hc
      have hm := Dist.expect_mono (Dist.uniformFin grp.order grp.order_pos) _ _ hInner
      rwa [Dist.expect_const] at hm
    have hm := Dist.expect_mono (Dist.uniformFin grp.order grp.order_pos) _ _ hOuter
    rwa [Dist.expect_const] at hm
  intro OpI' Op' evalOp' D hD
  have hfund := C.fundamental evalOp' D
  have hbad := hprobBad evalOp' D hD
  grind

/-! ### Complete Hashed ElGamal `OTUC-ROM` Constructive Proof Tree & Security Theorem -/

/-- Complete constructive `IndProof` of **Hashed ElGamal `OTUC-ROM` from `DDH`**
for `q`-query ROM adversaries, with statistical ROM gap `q / |G|` and explicit programmable-ROM
reduction `ddhToHashedElGamalROMRed`! -/
def ddh_hashedElGamal_rom_proof (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G] (n q : Nat) :
    IndProof evalOp
      (IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G))
      WinAssumptions.empty (.ofNat q)
      (hashedElGamalROMReal G n) (hashedElGamalROMIdeal G n) :=
  -- Hop 1: real ≈ eagerReal
  IndProof.trans (hashedElGamalEagerReal G n) (.ofNat q)
    (IndProof.ofObsEq (hashedElGamal_real_obsEq_eager G n))
  -- Hop 2: eagerReal ≈ R ◇ ddhReal
  (IndProof.trans ((ddhToHashedElGamalROMRed (Op := Op) G n).apply evalOp (ddhRealOracle G)) (.ofNat q)
    (IndProof.ofObsEq (ObsClose.symm (hashedElGamal_redReal_obsEq_eager (evalOp := evalOp) G n)))
  -- Hop 3: R ◇ ddhReal ⟹ R ◇ ddhIdeal (assumption DDH!)
  (IndProof.trans ((ddhToHashedElGamalROMRed (Op := Op) G n).apply evalOp (ddhIdealOracle G)) (.ofNat q)
    (IndProof.reduction (ddhToHashedElGamalROMRed G n) (.ofNat q) .top
      (fun _ _ => Comp.QueryLe.top _ _) (IndProof.assumption () .top))
  -- Hop 4: R ◇ ddhIdeal ≈ eagerIdeal
  (IndProof.trans (hashedElGamalEagerIdeal G n) (.ofNat q)
    (IndProof.ofObsEq (hashedElGamal_redIdeal_obsEq_eager (evalOp := evalOp) G n))
  -- Hop 5: eagerIdeal ≈_{q/|G|} idealAug (BadEventCoupling on querying H(g^c))
  (IndProof.trans (hashedElGamalIdealAug G n) (.ofNat q)
    (IndProof.obsClose (.ofNat q) ((q : Rat) / (grp.order : Rat))
      (rat_div_nonneg (rat_natCast_nonneg q) (rat_natCast_nonneg grp.order))
      (hashedElGamal_eagerIdeal_obsClose_aug G n q))
  -- Hop 6: idealAug ≈ ideal
  (IndProof.ofObsEq (ObsClose.symm (hashedElGamal_ideal_obsEq_aug G n)))))))

/-- **Hashed ElGamal `OTUC-ROM` Security Theorem**:
for every `q`-query ROM distinguisher `D`,
`adv(D, HashedElGamal-OTUC-ROM) ≤ adv(ddh_hashedElGamal_rom_red D, DDH) + q / |G|`,
with the standalone executable programmable-ROM reduction `ddh_hashedElGamal_rom_red`! -/
theorem ddh_hashedElGamal_rom_security (G : Type) [grp : FiniteCyclicGroup G] [DecidableEq G]
    (n q : Nat) (D : AdversaryComp Op (HashedElGamalROMSpec G n) Bool)
    (hD : AdversaryQueryLe (.ofNat q) D) :
    unsignedAdvantage evalOp D (hashedElGamalROMReal G n) (hashedElGamalROMIdeal G n) ≤
      unsignedAdvantage evalOp ((ddh_hashedElGamal_rom_red (Op := Op) G n).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) +
      (q : Rat) / (grp.order : Rat) := by
  have hsound := computationalSoundness_ind (ddh_hashedElGamal_rom_proof (evalOp := evalOp) G n q) D hD
  have hwin : (compileInd (ddh_hashedElGamal_rom_proof (evalOp := evalOp) G n q)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (ddh_hashedElGamal_rom_proof (evalOp := evalOp) G n q)).statLoss =
      (q : Rat) / (grp.order : Rat) := by
    dsimp only [ddh_hashedElGamal_rom_proof, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    grind
  have hred : (compileInd (ddh_hashedElGamal_rom_proof (evalOp := evalOp) G n q)).indUnsignedSum evalOp D =
      unsignedAdvantage evalOp ((ddh_hashedElGamal_rom_red (Op := Op) G n).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
    dsimp only [IndReductionBundle.indUnsignedSum, IndAssumptions.single,
      ddh_hashedElGamal_rom_proof, compileInd, IndProof.ofObsEq,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single,
      OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary]
    have h0l : ∀ x : Rat, 0 + x = x := fun x => by grind
    have h0r : ∀ x : Rat, x + 0 = x := fun x => by grind
    simp only [h0l, h0r]
    rfl
  rw [hred, hwin, hstat] at hsound
  grind

end HashedElGamalROM

end ConstructiveReductions.Examples
