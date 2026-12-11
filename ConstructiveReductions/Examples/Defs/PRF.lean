import ConstructiveReductions.Examples.Defs.Common

/-!
# Pseudorandom Functions (`PRF`) & Lazy Random Function Oracle

Defines `PRF` and its `SecurePRF` indistinguishability game comparing real `F(k, ·)`
against a lazy-cached uniform random function `RF`.
-/

namespace ConstructiveReductions.Examples

/-- A deterministic keyed function `F : Key → In → Out`. -/
structure PRF (Key In Out : Type) where
  eval : Key → In → Out

/-- Oracle specification for a PRF game: query `x : In` returns `Out`. -/
abbrev PRFSpec (In Out : Type) : OracleSpec In := singleSpec In Out

/-- Real PRF oracle: samples a uniform key `k` at setup and returns `F.eval k x`. -/
def PRF.realOracle {Key In Out : Type} [ComputableSample Key] (F : PRF Key In Out) :
    OracleImpl (PRFSpec In Out) where
  stateType := Key
  initialState := ComputableSample.uniformDist Key
  queries x k := Dist.pure (F.eval k x, k)

/-- Lazy-cached random function table: maps previously queried inputs `In` to their sampled `Out`. -/
abbrev RFTable (In Out : Type) := List (In × Out)

/-- Lookup in an association list `RFTable`. -/
def RFTable.lookup {In Out : Type} [DecidableEq In] (tbl : RFTable In Out) (x : In) : Option Out :=
  match tbl with
  | [] => none
  | (k, v) :: rest => if x = k then some v else RFTable.lookup rest x

/-- Looking up any key in the empty `RFTable` returns `none`. -/
@[simp, simp_rf] theorem RFTable.lookup_nil {In Out : Type} [DecidableEq In] (x : In) :
    RFTable.lookup ([] : RFTable In Out) x = none := rfl

/-- Looking up the freshly inserted key `x` in `(x, v) :: tbl` returns `some v`. -/
@[simp, simp_rf] theorem RFTable.lookup_cons_self {In Out : Type} [DecidableEq In]
    (x : In) (v : Out) (tbl : RFTable In Out) :
    RFTable.lookup ((x, v) :: tbl) x = some v := by
  simp [RFTable.lookup]

/-- Looking up a key `y ≠ x` in `(x, v) :: tbl` skips the head entry. -/
@[simp_rf] theorem RFTable.lookup_cons_ne {In Out : Type} [DecidableEq In]
    {x y : In} (hne : y ≠ x) (v : Out) (tbl : RFTable In Out) :
    RFTable.lookup ((x, v) :: tbl) y = RFTable.lookup tbl y := by
  simp [RFTable.lookup, hne]

/-- Ideal Random Function oracle (lazy-cached): on query `x`, returns cached value if `x` was
previously queried, otherwise samples `y ← Out` uniformly and caches `(x, y)`. -/
def PRF.randomFunctionOracle (In Out : Type) [DecidableEq In] [ComputableSample Out] :
    OracleImpl (PRFSpec In Out) where
  stateType := RFTable In Out
  initialState := Dist.pure []
  queries x tbl :=
    match tbl.lookup x with
    | some y => Dist.pure (y, tbl)
    | none => (ComputableSample.uniformDist Out).map (fun y => (y, (x, y) :: tbl))

/-- The `SecurePRF` indistinguishability game for `F`. -/
def SecurePRF {Key In Out : Type} [DecidableEq In] [ComputableSample Key] [ComputableSample Out]
    (F : PRF Key In Out) : IndGame (PRFSpec In Out) where
  left  := F.realOracle
  right := PRF.randomFunctionOracle In Out

/-- Single-assumption suite containing `SecurePRF F`. -/
def SecurePRFAssumptions {Key In Out : Type} [DecidableEq In] [ComputableSample Key]
    [ComputableSample Out] (F : PRF Key In Out) : IndAssumptions Unit :=
  IndAssumptions.single F.realOracle (PRF.randomFunctionOracle In Out)

end ConstructiveReductions.Examples
