import ConstructiveReductions.Examples.Defs.MAC
import ConstructiveReductions.Examples.Defs.PRF

/-!
# Fixed Hash Functions, Collision Resistance (`WinGame`), and `E_k ∘ H` (Bernstein–Lange B.7)

Formalizes the **Bernstein–Lange Appendix B.7** fixed-function security setting:
- A *fixed* unkeyed hash function `H : Msg → Digest` (no random salt, no key family!).
- `CollisionResistanceGame H`: a native `WinGame` over `EmptySpec` where an adversary outputs
  `(m₁, m₂) : Msg × Msg` and wins iff `m₁ ≠ m₂ ∧ H m₁ = H m₂`.
- `hashThenPrfMac F H`: the standard MAC `m ↦ F.eval k (H m)`.
-/

namespace ConstructiveReductions.Examples

/-- A fixed (unkeyed) hash function `H : Msg → Digest`, as in Bernstein–Lange Appendix B.7. -/
structure FixedHash (Msg Digest : Type) where
  eval : Msg → Digest

/-- Trivial empty oracle implementation (for non-interactive search games like fixed-function CR). -/
def emptyOracleImpl : OracleImpl EmptySpec where
  stateType := Unit
  initialState := Dist.pure ()
  queries q _ := Empty.elim q

/-- **Fixed-Function Collision Resistance (`CollisionResistanceGame`)**:
a native `WinGame` with no oracles (`EmptySpec`) where the adversary wins iff it outputs
two distinct messages `m₁ ≠ m₂` with `H.eval m₁ = H.eval m₂`. -/
def CollisionResistanceGame {Msg Digest : Type} [DecidableEq Msg] [DecidableEq Digest]
    (H : FixedHash Msg Digest) : WinGame EmptySpec (Msg × Msg) where
  impl := emptyOracleImpl
  win out _ := decide (out.1 ≠ out.2 ∧ H.eval out.1 = H.eval out.2)

/-- **Hash-then-PRF MAC (`E_k ∘ H`)** from Bernstein–Lange Appendix B.7:
authenticates message `m` by computing `F.eval k (H.eval m)`. -/
def hashThenPrfMac {Key Msg Digest Tag : Type} [DecidableEq Tag]
    (F : PRF Key Digest Tag) (H : FixedHash Msg Digest) : MAC Key Msg Tag :=
  MAC.ofFn (fun k m => F.eval k (H.eval m))

end ConstructiveReductions.Examples
