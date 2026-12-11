import Lean

/-!
# Custom Simp Attributes (`Tactic.SimpAttrDefs`)

Registers the four domain-specific `simp` attribute sets used by `ConstructiveReductions` tactics:
- `simp_dist`: `Dist` monad laws, expectation linearity, uniform-shift & point-mass identities.
- `simp_red`: `OracleReduction.apply`, `evalReduction`, `evalAdversaryState`, and `Comp` monad laws.
- `simp_sound`: `compileInd`, `compileWin`, `IndReductionBundle`, and `ReductionFamily` soundness unfolding.
- `simp_rf`: `RFTable` lookup/insert and `hasDup` lazy-table simplification rules.
-/

/-- Simplification lemmas for exact rational distributions (`Dist`). -/
register_simp_attr simp_dist

/-- Simplification lemmas for `OracleReduction` / `Comp` evaluation. -/
register_simp_attr simp_red

/-- Simplification lemmas for `compileInd` / `IndReductionBundle` soundness extraction. -/
register_simp_attr simp_sound

/-- Simplification lemmas for `RFTable` and lazy random-function tables. -/
register_simp_attr simp_rf
