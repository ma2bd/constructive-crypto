import ConstructiveCrypto.Comp.ENat
import ConstructiveCrypto.Comp.Dist
import ConstructiveCrypto.Comp.Comp
import ConstructiveCrypto.Comp.Rand
import ConstructiveCrypto.Comp.OracleImpl
import ConstructiveCrypto.Comp.Reduction
import ConstructiveCrypto.Comp.ReductionFamily
import ConstructiveCrypto.Semantics.Game
import ConstructiveCrypto.Semantics.ObsClose
import ConstructiveCrypto.Semantics.UntilBad
import ConstructiveCrypto.Semantics.HCoeff
import ConstructiveCrypto.Calculus.Assumptions
import ConstructiveCrypto.Calculus.ProofTree
import ConstructiveCrypto.Calculus.Compile
import ConstructiveCrypto.Calculus.Soundness
import ConstructiveCrypto.Calculus.Composition
import ConstructiveCrypto.Cost.ResourceAlgebra
import ConstructiveCrypto.Cost.ConstructivityB4
import ConstructiveCrypto.Tactic.GameHopping
import ConstructiveCrypto.Examples.Defs
import ConstructiveCrypto.Examples.Proofs
import ConstructiveCrypto.Examples.Showcases
import ConstructiveCrypto.Leaderboard

/-!
# ConstructiveCrypto

A Lean 4 framework for constructive, black-box reduction proofs in cryptography,
inspired by Bernstein & Lange (ePrint 2012/318, Appendices B.4, B.6, B.7) with
feature parity to Hopscotch.
-/
