import ConstructiveReductions.Comp.ENat
import ConstructiveReductions.Comp.Dist
import ConstructiveReductions.Comp.Comp
import ConstructiveReductions.Comp.Rand
import ConstructiveReductions.Comp.OracleImpl
import ConstructiveReductions.Comp.Reduction
import ConstructiveReductions.Comp.ReductionFamily
import ConstructiveReductions.Semantics.Game
import ConstructiveReductions.Semantics.ObsClose
import ConstructiveReductions.Semantics.UntilBad
import ConstructiveReductions.Semantics.HCoeff
import ConstructiveReductions.Semantics.Counting
import ConstructiveReductions.Calculus.Assumptions
import ConstructiveReductions.Calculus.ProofTree
import ConstructiveReductions.Calculus.Compile
import ConstructiveReductions.Calculus.Soundness
import ConstructiveReductions.Calculus.Composition
import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Cost.ConstructivityB4
import ConstructiveReductions.Tactic.SimpAttrDefs
import ConstructiveReductions.Tactic.SimpAttrs
import ConstructiveReductions.Tactic.Automation
import ConstructiveReductions.Tactic.GameHopping
import ConstructiveReductions.Examples.Defs
import ConstructiveReductions.Examples.Proofs
import ConstructiveReductions.Examples.Showcases
import ConstructiveReductions.Leaderboard

/-!
# ConstructiveReductions

**Executable, machine-checked cryptographic security reductions in Lean 4.**

A pure Lean 4 framework for mechanizing cryptographic security proofs in which reductions are
explicit computational objects rather than existential witnesses, inspired by Rogaway's
explicit-reduction approach and Bernstein & Lange (ePrint 2012/318, Appendices B.4, B.6, B.7)
with feature parity to Hopscotch.
-/
