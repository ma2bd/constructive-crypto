import ConstructiveCrypto

/-!
# ConstructiveCrypto Executable Smoke Tests

Runs compiled, 0-`Classical.choice` cryptographic reductions directly via `AdversaryComp.exec` + `StdGen`,
and cross-checks exact rational advantages via `Dist.probBool` against our proved security theorems.
-/

open ConstructiveCrypto
open ConstructiveCrypto.Examples

private def assertCheck (label : String) (ok : Bool) : IO Unit := do
  if ok then
    IO.println s!"[PASS] {label}"
  else
    throw <| IO.userError s!"[FAIL] {label}"

/-! ## Test 1: ElGamal OTUC-Pub → DDH (`ddh_elGamal_otuc_red`) -/

/-- Exact DDH distinguisher built by running a toy ElGamal OTUC-Pub adversary (using discrete log
in `AddCyclicGroup 6`, order 7) through our compiled `ddh_elGamal_otuc_red`! -/
private def toyElGamalAdv :
    AdversaryComp EmptySpec (pairSpec Unit (AddCyclicGroup 6) (AddCyclicGroup 6) (Option (AddCyclicGroup 6 × AddCyclicGroup 6))) Bool :=
  (AdversaryComp.query (Sum.inl ())).bind fun pk =>
  (AdversaryComp.query (Sum.inr (AddCyclicGroup.mk ⟨0, by decide⟩))).bind fun ctOpt =>
    match ctOpt with
    | none => Comp.pure false
    | some (c₁, c₂) =>
      -- In `AddCyclicGroup 6` (additive notation mod 7), real ElGamal encryption of `0` satisfies
      -- `c₂ = log(pk) * c₁ (mod 7)`!
      let expected := FiniteCyclicGroup.pow c₁ (FiniteCyclicGroup.log pk).val
      Comp.pure (decide (c₂ = expected))

private def execDDHTrials (n : Nat) (real : Bool)
    (D : AdversaryComp EmptySpec (DDHSpec (AddCyclicGroup 6)) Bool) (seed : Nat) : Nat :=
  let rec loop (k : Nat) (hits : Nat) (g : StdGen) : Nat :=
    match k with
    | 0 => hits
    | k' + 1 =>
      let (a, g) := RandSpec.toStdGen (.uniformFin 7 (by decide)) g
      let (b, g) := RandSpec.toStdGen (.uniformFin 7 (by decide)) g
      let (c, g) := RandSpec.toStdGen (.uniformFin 7 (by decide)) g
      let g_a := FiniteCyclicGroup.pow (FiniteCyclicGroup.gen : AddCyclicGroup 6) a.val
      let g_b := FiniteCyclicGroup.pow (FiniteCyclicGroup.gen : AddCyclicGroup 6) b.val
      let g_z :=
        if real then FiniteCyclicGroup.pow (FiniteCyclicGroup.gen : AddCyclicGroup 6) (a.val * b.val)
        else FiniteCyclicGroup.pow (FiniteCyclicGroup.gen : AddCyclicGroup 6) c.val
      let ddhHandler : Comp.QueryImpl (DDHSpec (AddCyclicGroup 6)) (StateT Unit (StateM StdGen)) :=
        fun _ => pure (g_a, g_b, g_z)
      let ((out, _), g') := ((AdversaryComp.exec EmptyOpEval ddhHandler D).run ()).run g
      loop k' (if out then hits + 1 else hits) g'
  loop n 0 (mkStdGen seed)

private def testElGamalDDH : IO Unit := do
  let ddhAdv := (ddh_elGamal_otuc_red (Op := EmptySpec) (AddCyclicGroup 6)).applyToAdversary toyElGamalAdv
  let realHits := execDDHTrials 200 true ddhAdv 42
  let randHits := execDDHTrials 200 false ddhAdv 1337
  -- Real DDH must hit 200/200; random DDH hits ~200/7 ≈ 28.6 (strictly < 100).
  assertCheck s!"ElGamal→DDH runtime exec (real={realHits}/200, rand={randHits}/200)"
    (realHits == 200 && randHits < 100)
  -- Exact rational advantage cross-check: `adv(D, ElGamal-OTUC) == adv(R(D), DDH) == 6/7`!
  let advElg := unsignedAdvantage EmptyOpEval toyElGamalAdv
    (elGamal (AddCyclicGroup 6)).otucPubReal
    (elGamal (AddCyclicGroup 6)).otucPubIdeal
  let advDDH := unsignedAdvantage EmptyOpEval ddhAdv
    (ddhRealOracle (AddCyclicGroup 6))
    (ddhIdealOracle (AddCyclicGroup 6))
  assertCheck s!"ElGamal→DDH exact rational advantage (ElG={advElg}, DDH={advDDH}, expected=6/7)"
    (advElg == (6 : Rat) / 7 && advDDH == (6 : Rat) / 7)

/-! ## Test 2: Length-Tripling PRG (`lengthTriplingPRG_red`) -/

private def toyWeakPRG : PRG 2 2 where
  eval s := s ++ s

private def toyTriplingAdv : AdversaryComp EmptySpec (PRGSpec 2 4) Bool :=
  (AdversaryComp.query ()).bind fun out =>
    let b0 := BitVec.extractLsb' 0 2 out
    let b1 := BitVec.extractLsb' 2 2 out
    let b2 := BitVec.extractLsb' 4 2 out
    Comp.pure (decide (b0 = b1 && b1 = b2))

private def execPRGTrials (n : Nat) (real : Bool)
    (D : AdversaryComp EmptySpec (PRGSpec 2 2) Bool) (seed : Nat) : Nat :=
  let rec loop (k : Nat) (hits : Nat) (g : StdGen) : Nat :=
    match k with
    | 0 => hits
    | k' + 1 =>
      let handler : Comp.QueryImpl (PRGSpec 2 2) (StateT Unit (StateM StdGen)) := fun _ => do
        if real then
          let i ← StateT.lift (RandSpec.toStdGen (.uniformFin 4 (by decide)))
          pure (toyWeakPRG.eval (BitVec.ofFin i))
        else
          let i ← StateT.lift (RandSpec.toStdGen (.uniformFin 16 (by decide)))
          pure (BitVec.ofFin i)
      let ((out, _), g') := ((AdversaryComp.exec EmptyOpEval handler D).run ()).run g
      loop k' (if out then hits + 1 else hits) g'
  loop n 0 (mkStdGen seed)

private def testLengthTriplingPRG : IO Unit := do
  let prgRedAdv := (lengthTriplingPRG_red (Op := EmptySpec) toyWeakPRG).applyToAdversary toyTriplingAdv
  let realHits := execPRGTrials 400 true prgRedAdv 7
  let randHits := execPRGTrials 400 false prgRedAdv 99
  -- Exact advantages: `adv(D, G₃) = 15/16`, so `adv(R(D), G) = 15/32 ≈ 0.46875`.
  assertCheck s!"LengthTripling PRG runtime exec (real={realHits}/400, rand={randHits}/400)"
    (realHits > randHits + 100)
  let advG3 := unsignedAdvantage EmptyOpEval toyTriplingAdv
    (lengthTriplingPRG toyWeakPRG).realOracle
    (PRG.idealOracle 2 4)
  let advG := unsignedAdvantage EmptyOpEval prgRedAdv
    toyWeakPRG.realOracle
    (PRG.idealOracle 2 2)
  assertCheck s!"LengthTripling PRG exact rational identity (G₃={advG3}, 2*G={2 * advG})"
    (advG3 == (15 : Rat) / 16 && advG3 == 2 * advG)

/-! ## Test 3: Bernstein–Lange B.7 Fixed-Hash Collision Extraction (`hashMac_cr_red`) -/

/-- Concrete fixed unkeyed hash `BitVec 6 → BitVec 3` keeping the low 3 bits.
Distinct inputs `0x05#6` and `0x0d#6` collide (`H(5) = H(13) = 5`)! -/
private def toyTruncHash : FixedHash (BitVec 6) (BitVec 3) where
  eval m := BitVec.truncate 3 m

/-- Concrete EUF-CMA forger exploiting the collision `H(5) = H(13)`:
queries signing oracle on `m₁ = 5#6` to obtain tag `t`, then outputs forgery `(13#6, t)`! -/
private def toyCollidingForger :
    AdversaryComp EmptySpec (singleSpec (BitVec 6) (BitVec 3)) (BitVec 6 × BitVec 3) :=
  (AdversaryComp.query (5#6)).bind fun t =>
    Comp.pure (13#6, t)

private def testHashThenPrfMacCollision : IO Unit := do
  let colFinder := (hashMac_cr_red (Op := EmptySpec) (Tag := BitVec 3) toyTruncHash).applyToAdversary toyCollidingForger
  let emptyHandler : Comp.QueryImpl EmptySpec (StateT Unit (StateM StdGen)) := fun e => Empty.elim e
  let (((m₁, m₂), _), _) := ((AdversaryComp.exec EmptyOpEval emptyHandler colFinder).run ()).run (mkStdGen 2026)
  let validCollision := decide (m₁ ≠ m₂ ∧ toyTruncHash.eval m₁ = toyTruncHash.eval m₂)
  assertCheck s!"B.7 E_k∘H collision finder extracted ({m₁.toNat}, {m₂.toNat}) with H={toyTruncHash.eval m₁ |>.toNat}"
    validCollision

/-! ## Test 4: Composed ElGamal IND-CPA-Pub (`ddh_elGamal_indCpaPub_red`) -/

private def toyIndCpaPubAdv :
    AdversaryComp EmptySpec (pairSpec Unit (AddCyclicGroup 6) (AddCyclicGroup 6 × AddCyclicGroup 6) (AddCyclicGroup 6 × AddCyclicGroup 6)) Bool :=
  (AdversaryComp.query (Sum.inl ())).bind fun pk =>
  (AdversaryComp.query (Sum.inr (AddCyclicGroup.mk ⟨0, by decide⟩, AddCyclicGroup.mk ⟨1, by decide⟩))).bind fun (c₁, c₂) =>
    let expected := FiniteCyclicGroup.pow c₁ (FiniteCyclicGroup.log pk).val
    Comp.pure (decide (c₂ = expected))

private def testComposedElGamalIndCpaPub : IO Unit := do
  let ddhAdv := (ddh_elGamal_indCpaPub_red (Op := EmptySpec) (AddCyclicGroup 6) 2 (by decide)).applyToAdversary toyIndCpaPubAdv
  let realHits := execDDHTrials 400 true ddhAdv 123
  let randHits := execDDHTrials 400 false ddhAdv 456
  -- Exact bound: `adv(D, IND-CPA-Pub) = 1`, weight `2 * q = 4`, so `adv(R(D), DDH) = 1/4 = 0.25`!
  let advPub := unsignedAdvantage EmptyOpEval toyIndCpaPubAdv
    ((elGamal (AddCyclicGroup 6)).indCpaPubOracle false)
    ((elGamal (AddCyclicGroup 6)).indCpaPubOracle true)
  let advDDH := unsignedAdvantage EmptyOpEval ddhAdv
    (ddhRealOracle (AddCyclicGroup 6))
    (ddhIdealOracle (AddCyclicGroup 6))
  assertCheck s!"Composed ElGamal IND-CPA-Pub→DDH (real={realHits}/400, rand={randHits}/400, advPub={advPub}, 4*advDDH={4 * advDDH})"
    (advPub == 1 && advPub ≤ 4 * advDDH)

/-- Entry point for executable reduction smoke tests. -/
def main : IO Unit := do
  IO.println "=== ConstructiveCrypto Executable Reduction Smoke Tests ==="
  testElGamalDDH
  testLengthTriplingPRG
  testHashThenPrfMacCollision
  testComposedElGamalIndCpaPub
  IO.println "All executable smoke tests PASSED!"
