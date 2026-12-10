import ConstructiveReductions.Examples.Defs.SymEnc

/-!
# Message Authentication Codes (`MAC`), Unforgeability, and Encrypt-then-MAC

Defines:
- `MAC`: deterministic message authentication code `(tag, verify)` with `DecidableEq`.
- `MACUnforgeability`: Hopscotch's 2-oracle distinguishing formulation (real verify vs ideal
  verify returning `false` on unqueried pairs) used in the `Encrypt-then-MAC` IND-CCA proof.
- `EUFCMAGame`: native `WinGame` existential unforgeability under chosen-message attack
  used in the Bernstein–Lange Appendix B.7 `E_k ∘ H` showcase!
- `encryptThenMac`: standard Encrypt-then-MAC composition `SymEnc` + `MAC`.
-/

namespace ConstructiveReductions.Examples

/-- A deterministic Message Authentication Code `MAC Key Msg Tag`. -/
structure MAC (Key Msg Tag : Type) where
  tag    : Key → Msg → Tag
  verify : Key → Msg → Tag → Bool

/-- Canonical MAC built from any keyed function `f : Key → Msg → Tag`. -/
def MAC.ofFn {Key Msg Tag : Type} [DecidableEq Tag] (f : Key → Msg → Tag) : MAC Key Msg Tag where
  tag := f
  verify k m t := decide (f k m = t)

/-! ### Hopscotch 2-Oracle `MACUnforgeability` (Indistinguishability Formulation) -/

/-- Oracle specification for 2-oracle MAC unforgeability:
left = `sign : Msg → Tag`, right = `verify : Msg × Tag → Bool`. -/
abbrev MACSpec (Msg Tag : Type) : OracleSpec (Msg ⊕ (Msg × Tag)) :=
  pairSpec Msg Tag (Msg × Tag) Bool

/-- Real MAC oracle: tags messages and verifies `(m, t)` using the real key `k`
(returning `false` for already-tagged `(m, t)` pairs so both oracles focus strictly on forgeries). -/
def MAC.realUFOracle {Key Msg Tag : Type} [DecidableEq Msg] [DecidableEq Tag]
    [ComputableSample Key] (M : MAC Key Msg Tag) : OracleImpl (MACSpec Msg Tag) where
  stateType := Key × List (Msg × Tag)
  initialState := (ComputableSample.uniformDist Key).map (fun k => (k, []))
  queries q st :=
    match q with
    | .inl m =>
      let t := M.tag st.1 m
      Dist.pure (t, (st.1, (m, t) :: st.2))
    | .inr (m, t) =>
      if (m, t) ∈ st.2 then Dist.pure (false, st)
      else Dist.pure (M.verify st.1 m t, st)

/-- Ideal MAC oracle: tags messages with real key `k`, but ALWAYS returns `false` on verify!
Indistinguishability of `realUFOracle` and `idealUFOracle` is exact strong existential
unforgeability (matching Hopscotch's `MACUnforgeability`). -/
def MAC.idealUFOracle {Key Msg Tag : Type} [DecidableEq Msg] [DecidableEq Tag]
    [ComputableSample Key] (M : MAC Key Msg Tag) : OracleImpl (MACSpec Msg Tag) where
  stateType := Key × List (Msg × Tag)
  initialState := (ComputableSample.uniformDist Key).map (fun k => (k, []))
  queries q st :=
    match q with
    | .inl m =>
      let t := M.tag st.1 m
      Dist.pure (t, (st.1, (m, t) :: st.2))
    | .inr _ =>
      Dist.pure (false, st)

/-- **Strong MAC Unforgeability (`MACUnforgeability`)** as an `IndGame`. -/
def MACUnforgeability {Key Msg Tag : Type} [DecidableEq Msg] [DecidableEq Tag]
    [ComputableSample Key] (M : MAC Key Msg Tag) : IndGame (MACSpec Msg Tag) where
  left  := M.realUFOracle
  right := M.idealUFOracle

/-! ### Native `WinGame` Formulation: Existential Unforgeability (`EUFCMAGame`) -/

/-- Signing-only oracle for EUF-CMA winning game: query `m : Msg` returns `t = M.tag k m`
and records `m` in the queried-message log. -/
def MAC.signOracle {Key Msg Tag : Type} [ComputableSample Key] (M : MAC Key Msg Tag) :
    OracleImpl (singleSpec Msg Tag) where
  stateType := Key × List Msg
  initialState := (ComputableSample.uniformDist Key).map (fun k => (k, []))
  queries m st :=
    let t := M.tag st.1 m
    Dist.pure (t, (st.1, m :: st.2))

/-- **EUF-CMA (`EUFCMAGame`)** as a native `WinGame`: the adversary queries the signing oracle
and outputs a candidate forgery `(m*, t*) : Msg × Tag`; it wins iff `m*` was never queried
and `M.verify k m* t* = true`. -/
def EUFCMAGame {Key Msg Tag : Type} [DecidableEq Msg] [ComputableSample Key]
    (M : MAC Key Msg Tag) : WinGame (singleSpec Msg Tag) (Msg × Tag) where
  impl := M.signOracle
  win out st := decide (out.1 ∉ st.2) && M.verify st.1 out.1 out.2

/-! ### Encrypt-then-MAC Construction -/

/-- **Encrypt-then-MAC (`encryptThenMac`)**: encrypts `m` with `E` under `k_e` to obtain `c`,
then authenticates `c` with `M` under `k_m` to produce `(c, t)`. Decryption checks `M.verify`
before calling `E.dec`. -/
def encryptThenMac {Ke Km Msg Rand Cipher Tag : Type}
    (E : SymEnc Ke Msg Rand Cipher) (M : MAC Km Cipher Tag) :
    SymEnc (Ke × Km) Msg Rand (Cipher × Tag) where
  enc k m r :=
    let c := E.enc k.1 m r
    (c, M.tag k.2 c)
  dec k ct :=
    if M.verify k.2 ct.1 ct.2 then E.dec k.1 ct.1 else none

end ConstructiveReductions.Examples
