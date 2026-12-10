import ConstructiveReductions.Examples.Defs.Common

/-!
# Pseudorandom Generators (`PRG`) and Length-Tripling Construction

Defines `PRG`, its `SecurePRG` indistinguishability game (real PRG output vs uniform random
bitstring), and the length-tripling PRG built from a length-doubling PRG.
-/

namespace ConstructiveReductions.Examples

/-- A deterministic pseudorandom generator stretching `l`-bit seeds to `(l + s)`-bit outputs. -/
structure PRG (l s : Nat) where
  eval : BitVec l → BitVec (l + s)

/-- Oracle specification for a single-shot PRG distinguishing game: query `()` returns `BitVec (l + s)`. -/
abbrev PRGSpec (l s : Nat) : OracleSpec Unit := singleSpec Unit (BitVec (l + s))

/-- Real PRG oracle: samples `seed ← BitVec l` at initialization and answers queries with `G(seed)`. -/
def PRG.realOracle {l s : Nat} (G : PRG l s) : OracleImpl (PRGSpec l s) where
  stateType := BitVec l
  initialState := Dist.uniformBitVec l
  queries _ seed := Dist.pure (G.eval seed, seed)

/-- Ideal PRG oracle: samples `y ← BitVec (l + s)` at initialization and answers queries with `y`. -/
def PRG.idealOracle (l s : Nat) : OracleImpl (PRGSpec l s) where
  stateType := BitVec (l + s)
  initialState := Dist.uniformBitVec (l + s)
  queries _ y := Dist.pure (y, y)

/-- The `SecurePRG` indistinguishability game for `G : PRG l s`. -/
def SecurePRG {l s : Nat} (G : PRG l s) : IndGame (PRGSpec l s) where
  left  := G.realOracle
  right := PRG.idealOracle l s

/-- Single-assumption suite containing `SecurePRG G`. -/
def SecurePRGAssumptions {l s : Nat} (G : PRG l s) : IndAssumptions Unit :=
  IndAssumptions.single G.realOracle (PRG.idealOracle l s)

/-- Multi-sample PRG oracle (used in GGM): each query `()` draws a fresh seed / fresh output! -/
def PRG.freshRealOracle {l s : Nat} (G : PRG l s) : OracleImpl (PRGSpec l s) :=
  OracleImpl.stateless (PRGSpec l s) (fun _ => (Dist.uniformBitVec l).map G.eval)

/-- Multi-sample ideal PRG oracle: each query `()` draws a fresh uniform `BitVec (l + s)`. -/
def PRG.freshIdealOracle (l s : Nat) : OracleImpl (PRGSpec l s) :=
  OracleImpl.stateless (PRGSpec l s) (fun _ => Dist.uniformBitVec (l + s))

/-- **Length-tripling PRG** built from a length-doubling PRG `G : PRG l l`:
given seed `x : BitVec l`, compute `(a, b) := split (G x)` and `(c, d) := split (G b)`,
and return `a ++ c ++ d : BitVec (l + (l + l))`. -/
def lengthTriplingPRG {l : Nat} (G : PRG l l) : PRG l (l + l) where
  eval seed :=
    let (a, b) := bitVecSplit (G.eval seed)
    let (c, d) := bitVecSplit (G.eval b)
    (a ++ (c ++ d)).cast (by omega)

end ConstructiveReductions.Examples
