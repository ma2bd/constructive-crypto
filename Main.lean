import ConstructiveReductions

/-!
# ConstructiveReductions Executable Smoke Tests

Runs compiled, 0-`Classical.choice` cryptographic reductions directly via `AdversaryComp.exec` + `StdGen`,
and cross-checks exact rational advantages via `Dist.probBool` against our proved security theorems.
-/

open ConstructiveReductions
open ConstructiveReductions.Examples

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

/-! ## Test 5: 3-Round Luby–Rackoff Feistel (`feistel3_prf_red`) -/

/-- Linear (broken) toy PRF on `BitVec 2`: `F_k(x) = x ^^^ k`. -/
private def toyBrokenPRF : PRF (BitVec 2) (BitVec 2) (BitVec 2) where
  eval k x := x ^^^ k

/-- 2-query PRP distinguisher exploiting linearity of `feistel3 toyBrokenPRF`:
for `F_k(x) = x ^^^ k`, the left ciphertext half satisfies `s₂ = L ^^^ k₁ ^^^ k₂`,
so `(s₂ ^^^ L)` is invariant across queries! -/
private def toyFeistelAdv :
    AdversaryComp EmptySpec (PRFSpec (BitVec 2 × BitVec 2) (BitVec 2 × BitVec 2)) Bool :=
  (AdversaryComp.query (0#2, 0#2)).bind fun c₁ =>
  (AdversaryComp.query (1#2, 0#2)).bind fun c₂ =>
    Comp.pure (decide ((c₁.1 ^^^ 0#2) = (c₂.1 ^^^ 1#2)))

private def execPRFTrials (n : Nat) (real : Bool)
    (D : AdversaryComp EmptySpec (PRFSpec (BitVec 2) (BitVec 2)) Bool) (seed : Nat) : Nat :=
  let rec loop (k : Nat) (hits : Nat) (g : StdGen) : Nat :=
    match k with
    | 0 => hits
    | k' + 1 =>
      let (keyIdx, g) := RandSpec.toStdGen (.uniformFin 4 (by decide)) g
      let key : BitVec 2 := BitVec.ofFin keyIdx
      let handler : Comp.QueryImpl (PRFSpec (BitVec 2) (BitVec 2))
          (StateT (RFTable (BitVec 2) (BitVec 2)) (StateM StdGen)) := fun x => do
        if real then
          pure (toyBrokenPRF.eval key x)
        else
          let tbl ← get
          match RFTable.lookup tbl x with
          | some y => pure y
          | none =>
            let idx ← StateT.lift (RandSpec.toStdGen (.uniformFin 4 (by decide)))
            let y : BitVec 2 := BitVec.ofFin idx
            set ((x, y) :: tbl)
            pure y
      let ((out, _), g') := ((AdversaryComp.exec EmptyOpEval handler D).run []).run g
      loop k' (if out then hits + 1 else hits) g'
  loop n 0 (mkStdGen seed)

private def testLubyRackoffFeistel : IO Unit := do
  -- Bijectivity sanity check (`feistel3Inv` inverts `feistel3`)
  let invOk := (feistel3Inv toyBrokenPRF (1#2, 2#2, 3#2)
    ((feistel3 toyBrokenPRF).eval (1#2, 2#2, 3#2) (3#2, 1#2))) == (3#2, 1#2)
  assertCheck "Feistel-3R bijectivity check (feistel3Inv ∘ feistel3 = id)" invOk
  let prfAdv := (feistel3_prf_red (Op := EmptySpec) toyBrokenPRF).applyToAdversary toyFeistelAdv
  let realHits := execPRFTrials 400 true prfAdv 2027
  let randHits := execPRFTrials 400 false prfAdv 2028
  let advPRP := unsignedAdvantage EmptyOpEval toyFeistelAdv
    (SecurePRP (feistel3 toyBrokenPRF)).left
    (SecurePRP (feistel3 toyBrokenPRF)).right
  let advPRF := unsignedAdvantage EmptyOpEval prfAdv
    toyBrokenPRF.realOracle
    (PRF.randomFunctionOracle (BitVec 2) (BitVec 2))
  let tightLoss : Rat := ((2 * 1 : Nat) : Rat) / 4 + ((2 * 1 / 2 : Nat) : Rat) / 16
  assertCheck s!"Feistel-3R PRP→PRF (real={realHits}/400, rand={randHits}/400, advPRP={advPRP}, 3*advPRF+loss={3 * advPRF + tightLoss})"
    (realHits > randHits + 40 && advPRP ≤ 3 * advPRF + tightLoss)

/-! ## Test 6: Tight Weight-2 Random-Self-Reducibility ElGamal (`ddh_elGamal_tight_indCpaPub_red`) -/

private def testTightElGamalIndCpaPub : IO Unit := do
  let ddhAdv := (ddh_elGamal_tight_indCpaPub_red (Op := EmptySpec) (AddCyclicGroup 6)).applyToAdversary toyIndCpaPubAdv
  let realHits := execDDHTrials 400 true ddhAdv 777
  let randHits := execDDHTrials 400 false ddhAdv 888
  let advPub := unsignedAdvantage EmptyOpEval toyIndCpaPubAdv
    ((elGamal (AddCyclicGroup 6)).indCpaPubOracle false)
    ((elGamal (AddCyclicGroup 6)).indCpaPubOracle true)
  let advDDH := unsignedAdvantage EmptyOpEval ddhAdv
    (ddhRealOracle (AddCyclicGroup 6))
    (ddhIdealOracle (AddCyclicGroup 6))
  let tightBound : Rat := 2 * advDDH + (1 : Rat) / 7
  -- Exact tightness: `advPub = 1`, `advDDH = 3/7`, so `2 * (3/7) + 1/7 = 1 = advPub`!
  assertCheck s!"Tight Weight-2 ElGamal IND-CPA-Pub→DDH (real={realHits}/400, rand={randHits}/400, advPub={advPub}, 2*advDDH+1/7={tightBound})"
    (realHits > randHits + 100 && advPub == 1 && advDDH == (3 : Rat) / 7 && advPub ≤ tightBound)

/-! ## Test 7: Live Verified Constructive Proof Leaderboards -/

/-- Dummy 16-bit PRF instance used to instantiate the parametric Feistel leaderboard challenge. -/
private def benchPRF16Inst : PRFInst 16 where
  Key       := BitVec 16
  sampleKey := inferInstance
  F         := { eval := fun k x => x ^^^ k }

/-- Concrete order-11 `PrimeGroupInst` used to instantiate the parametric ElGamal leaderboard challenge. -/
private def benchGroup11Inst : PrimeGroupInst where
  G   := AddCyclicGroup 10
  grp := inferInstance

private def testVerifiedLeaderboards : IO Unit := do
  -- Leaderboard 1: 3-Round Luby–Rackoff Feistel (n = 16, q = 32, parametric over PRFHandle)
  let fTight  := (feistelTightParamSubmission 16 32).metrics benchPRF16Inst
  let fCoarse := (feistelCoarseParamSubmission 16 32).metrics benchPRF16Inst
  let fEntries := [fTight, fCoarse]
  assertCheck "Feistel Leaderboard: Tight strictly dominates Coarse (Pareto frontier size = 1)"
    (fTight.dominates fCoarse && !(fCoarse.dominates fTight) && (paretoFrontier fEntries).length == 1)
  IO.println ""
  IO.println (renderLeaderboard "3-Round Luby-Rackoff Feistel (n=16, q=32, opaque PRFOp)" ⟨200, 400⟩ ((1 : Rat) / 10) fEntries)

  -- Leaderboard 2A: ElGamal Multi-Message IND-CPA-Pub (|G|=11, q=2, parametric over GroupHandle) — small q favors Hybrid!
  let eHyb2   := (elGamalHybridParamSubmission 2 (by decide)).metrics benchGroup11Inst
  let eTight2 := (elGamalTightParamSubmission 2).metrics benchGroup11Inst
  let eEntries2 := [eHyb2, eTight2]
  assertCheck "ElGamal Leaderboard (q=2): genuine Pareto frontier (size = 2)"
    (!(eHyb2.dominates eTight2) && !(eTight2.dominates eHyb2) && (paretoFrontier eEntries2).length == 2)
  IO.println ""
  IO.println (renderLeaderboard "ElGamal IND-CPA-Pub (|G|=11, q=2, small-q regime)" ⟨50, 50⟩ ((1 : Rat) / 2) eEntries2)

  -- Leaderboard 2B: ElGamal Multi-Message IND-CPA-Pub (|G|=11, q=64, parametric over GroupHandle) — large q strongly favors Tight!
  let eHyb64   := (elGamalHybridParamSubmission 64 (by decide)).metrics benchGroup11Inst
  let eTight64 := (elGamalTightParamSubmission 64).metrics benchGroup11Inst
  let eEntries64 := [eHyb64, eTight64]
  assertCheck "ElGamal Leaderboard (q=64): genuine Pareto frontier (size = 2)"
    (!(eHyb64.dominates eTight64) && !(eTight64.dominates eHyb64) && (paretoFrontier eEntries64).length == 2)
  IO.println ""
  IO.println (renderLeaderboard "ElGamal IND-CPA-Pub (|G|=11, q=64, large-q regime)" ⟨1000, 1000⟩ ((1 : Rat) / 2) eEntries64)

/-! ## Test 8: H-Coefficients PRF-Pad (`prfPad_prf_red`) -/

/-- 2-query IND-CPA-Rand distinguisher against `prfPadSymEnc toyBrokenPRF`:
for `F_k(r) = r ^^^ k`, encrypting `0#2` twice gives `(r₁, r₁ ^^^ k)` and `(r₂, r₂ ^^^ k)`,
so `r₁ ^^^ c₁ = r₂ ^^^ c₂ = k` with probability `1`! -/
private def toyPrfPadAdv :
    AdversaryComp EmptySpec (SymEncSpec (BitVec 2) (BitVec 2 × BitVec 2)) Bool :=
  (AdversaryComp.query (0#2)).bind fun p₁ =>
  (AdversaryComp.query (0#2)).bind fun p₂ =>
    Comp.pure (decide ((p₁.1 ^^^ p₁.2) = (p₂.1 ^^^ p₂.2)))

private def testHCoeffPrfPad : IO Unit := do
  let prfAdv := (prfPad_prf_red (Op := EmptySpec) 2).applyToAdversary toyPrfPadAdv
  let realHits := execPRFTrials 400 true prfAdv 3001
  let randHits := execPRFTrials 400 false prfAdv 3002
  let advEnc := unsignedAdvantage EmptyOpEval toyPrfPadAdv
    (IndCpaRand (prfPadSymEnc toyBrokenPRF)).left
    (IndCpaRand (prfPadSymEnc toyBrokenPRF)).right
  let advPRF := unsignedAdvantage EmptyOpEval prfAdv
    toyBrokenPRF.realOracle
    (PRF.randomFunctionOracle (BitVec 2) (BitVec 2))
  let hCoeffLoss : Rat := ((2 * 1 / 2 : Nat) : Rat) / 4
  assertCheck s!"H-Coeff PRF-Pad IND-CPA-Rand→PRF (real={realHits}/400, rand={randHits}/400, advEnc={advEnc}, advPRF+1/4={advPRF + hCoeffLoss})"
    (realHits > randHits + 100 && advEnc ≤ advPRF + hCoeffLoss)

/-! ## Test 9: Programmable ROM Hashed ElGamal `OTUC-ROM` (`ddh_hashedElGamal_rom_red`) -/

/-- 3-query ROM adversary breaking Hashed ElGamal `OTUC-ROM` on `AddCyclicGroup 6`:
queries `pk ← getPK`, `(gb, ct) ← enc(0#2)`, solves `sk = log(pk)`, queries `pad ← H(gb^sk)`,
and outputs `decide (ct = pad)`! -/
private def toyHashedElGamalROMAdv :
    AdversaryComp EmptySpec (HashedElGamalROMSpec (AddCyclicGroup 6) 2) Bool :=
  (AdversaryComp.query (O := HashedElGamalROMSpec (AddCyclicGroup 6) 2) (.inl (.inl ()))).bind fun pk =>
  (AdversaryComp.query (O := HashedElGamalROMSpec (AddCyclicGroup 6) 2) (.inl (.inr 0#2))).bind fun res =>
    match res with
    | none => Comp.pure false
    | some (gb, ct) =>
      let sk := (FiniteCyclicGroup.log pk).val
      let shared := FiniteCyclicGroup.pow gb sk
      (AdversaryComp.query (O := HashedElGamalROMSpec (AddCyclicGroup 6) 2) (.inr shared)).bind fun pad =>
        Comp.pure (decide (ct = pad))

private def testHashedElGamalROM : IO Unit := do
  let ddhAdv := (ddh_hashedElGamal_rom_red (Op := EmptySpec) (AddCyclicGroup 6) 2).applyToAdversary
    toyHashedElGamalROMAdv
  let realHits := execDDHTrials 400 true ddhAdv 4001
  let randHits := execDDHTrials 400 false ddhAdv 4002
  let advROM := unsignedAdvantage EmptyOpEval toyHashedElGamalROMAdv
    (hashedElGamalROMReal (AddCyclicGroup 6) 2)
    (hashedElGamalROMIdeal (AddCyclicGroup 6) 2)
  let advDDH := unsignedAdvantage EmptyOpEval ddhAdv
    (ddhRealOracle (AddCyclicGroup 6))
    (ddhIdealOracle (AddCyclicGroup 6))
  let romLoss : Rat := (3 : Rat) / 7
  assertCheck s!"Programmable ROM Hashed ElGamal→DDH (real={realHits}/400, rand={randHits}/400, advROM={advROM}, advDDH+3/7={advDDH + romLoss})"
    (realHits > randHits + 100 && advROM ≤ advDDH + romLoss)

/-! ## Test 10: Generic Multi-User Hybrid Reduction (`multiUser_hybrid_red`) -/

/-- Computable single-user real/ideal coin oracle (`true` vs uniform `Bool`). -/
private def coinRealComp : ComputableOracleImpl EmptySpec (singleSpec Unit Bool) where
  stateType := Unit
  initialState := Comp.pure ()
  queries _ _ := Comp.pure (true, ())

private def coinIdealComp : ComputableOracleImpl EmptySpec (singleSpec Unit Bool) where
  stateType := Unit
  initialState := Comp.pure ()
  queries _ _ := (AdversaryComp.sample Bool).bind fun b => Comp.pure (b, ())

/-- 2-user adversary querying user 0 and user 1 and returning `b₀ && b₁`. -/
private def toyTwoUserAdv :
    AdversaryComp EmptySpec (MultiUserSpec 2 (singleSpec Unit Bool)) Bool :=
  (AdversaryComp.query (⟨0, by decide⟩, ())).bind fun b₀ =>
  (AdversaryComp.query (⟨1, by decide⟩, ())).bind fun b₁ =>
    Comp.pure (b₀ && b₁)

private def testMultiUserHybrid : IO Unit := do
  let suAdv := (multiUser_hybrid_red 2 (by decide) coinRealComp coinIdealComp).applyToAdversary toyTwoUserAdv
  let oL := coinRealComp.toOracleImpl EmptyOpEval
  let oR := coinIdealComp.toOracleImpl EmptyOpEval
  let advMU := unsignedAdvantage EmptyOpEval toyTwoUserAdv
    (multiUserOracle 2 oL) (multiUserOracle 2 oR)
  let advSU := unsignedAdvantage EmptyOpEval suAdv oL oR
  -- Exact: `advMU = 1 - 1/4 = 3/4`, `advSU = 3/8`, so `2 * advSU = 3/4 = advMU`!
  assertCheck s!"Generic 2-User Multi-User Hybrid (advMU={advMU}, 2*advSU={2 * advSU})"
    (advMU == (3 : Rat) / 4 && advSU == (3 : Rat) / 8 && advMU ≤ 2 * advSU)

/-! ## Test 11: Live 6-Axis Scheme-Design & Memory-Tightness Leaderboard -/

private def testSchemeDesignLeaderboard : IO Unit := do
  let mHyb     := (elGamalHybridSchemeSubmission 32 (by decide)).metrics benchGroup11Inst
  let mCached  := (elGamalTightCachedSchemeSubmission 32).metrics benchGroup11Inst
  let mZeroMem := (elGamalTightZeroMemSchemeSubmission 32).metrics benchGroup11Inst
  let board := [mHyb, mCached, mZeroMem]
  assertCheck "DDH Scheme Leaderboard (q=32): Tight(0-mem) dominates Tight(cached); 2-point Pareto frontier"
    (mZeroMem.dominates mCached && !(mHyb.dominates mZeroMem) && !(mZeroMem.dominates mHyb) &&
     (schemeParetoFrontier board).length == 2)
  IO.println ""
  IO.println (renderSchemeLeaderboard "DDH → IND-CPA-Pub PKE Design (|G|=11, q=32, 6-axis + PeakMem)" board)

/-! ## Test 12: Composable CC/SSProve DH Key Exchange + OTP → Secure Channel -/

private abbrev CCGroup := AddCyclicGroup 6

/-- Honest Alice+Bob availability test: Alice sends `m = g^3`, Bob receives `some m`. -/
private def toyCCAvailabilityAdv :
    AdversaryComp EmptySpec (FullSecChannelSpec CCGroup (CCGroup × CCGroup)) Bool :=
  let m : CCGroup := FiniteCyclicGroup.pow (FiniteCyclicGroup.gen (G := CCGroup)) 3
  (AdversaryComp.query (O := FullSecChannelSpec CCGroup (CCGroup × CCGroup)) (.inl m)).bind fun sent =>
  (AdversaryComp.query (O := FullSecChannelSpec CCGroup (CCGroup × CCGroup)) (.inr (.inl ()))).bind fun recv =>
    Comp.pure (sent && decide (recv = some m))

/-- Active wiretapper distinguisher against the composed DH+OTP secure channel over `AddCyclicGroup 6`. -/
private def toyCCSecChannelDist :
    AdversaryComp EmptySpec (FullSecChannelSpec CCGroup (CCGroup × CCGroup)) Bool :=
  let m : CCGroup := FiniteCyclicGroup.pow (FiniteCyclicGroup.gen (G := CCGroup)) 3
  (AdversaryComp.query (O := FullSecChannelSpec CCGroup (CCGroup × CCGroup)) (.inl m)).bind fun _ =>
  (AdversaryComp.query (O := FullSecChannelSpec CCGroup (CCGroup × CCGroup)) (.inr (.inr (.inl ())))).bind fun ctOpt =>
  (AdversaryComp.query (O := FullSecChannelSpec CCGroup (CCGroup × CCGroup)) (.inr (.inr (.inr ())))).bind fun tr =>
    let a := (FiniteCyclicGroup.log tr.1).val
    let b := (FiniteCyclicGroup.log tr.2).val
    let expected := FiniteCyclicGroup.mul m (FiniteCyclicGroup.pow (FiniteCyclicGroup.gen (G := CCGroup)) (a * b))
    Comp.pure (decide (ctOpt = some expected))

private def testCCSecureChannel : IO Unit := do
  let realWorld :=
    (dhSecChannelProtocol (Op := EmptySpec) CCGroup).apply EmptyOpEval
      (parOracle (authChannelOracle (CCGroup × CCGroup)) (authChannelOracle CCGroup))
  let idealWorld :=
    (dhSecChannelSimulator (Op := EmptySpec) CCGroup).apply EmptyOpEval
      (idealSecChannel CCGroup)
  let pAvailReal := (AdversaryComp.run EmptyOpEval toyCCAvailabilityAdv realWorld).probBool
  let pAvailIdeal := (AdversaryComp.run EmptyOpEval toyCCAvailabilityAdv idealWorld).probBool
  let ddhAdv := (dhSecChannel_ddh_red (Op := EmptySpec) CCGroup).applyToAdversary toyCCSecChannelDist
  let realHits := execDDHTrials 400 true ddhAdv 5001
  let randHits := execDDHTrials 400 false ddhAdv 5002
  let advChan := unsignedAdvantage EmptyOpEval toyCCSecChannelDist realWorld idealWorld
  let advDDH := unsignedAdvantage EmptyOpEval ddhAdv
    (ddhRealOracle CCGroup) (ddhIdealOracle CCGroup)
  assertCheck s!"CC/SSProve DH+OTP→SecChannel (avail={pAvailReal}/{pAvailIdeal}, real={realHits}/400, rand={randHits}/400, advChan={advChan}, advDDH={advDDH})"
    (pAvailReal == 1 && pAvailIdeal == 1 && realHits > randHits + 150 &&
     advChan == (6 : Rat) / 7 && advDDH == (6 : Rat) / 7 && advChan ≤ advDDH)

/-- Entry point for executable reduction smoke tests. -/
def main : IO Unit := do
  IO.println "=== ConstructiveReductions Executable Reduction Smoke Tests ==="
  testElGamalDDH
  testLengthTriplingPRG
  testHashThenPrfMacCollision
  testComposedElGamalIndCpaPub
  testLubyRackoffFeistel
  testTightElGamalIndCpaPub
  testVerifiedLeaderboards
  testHCoeffPrfPad
  testHashedElGamalROM
  testMultiUserHybrid
  testSchemeDesignLeaderboard
  testCCSecureChannel
  IO.println "\nAll executable smoke tests PASSED!"
