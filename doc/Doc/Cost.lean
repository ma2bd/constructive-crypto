import VersoManual
import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Cost.ConstructivityB4

open Verso.Genre Manual
open ConstructiveReductions

set_option pp.rawOnError true

#doc (Manual) "Cost Models and Printer Lifting" =>

%%%
shortTitle := "Cost & B.4 Lifting"
%%%

The Cost Layer directly mechanizes Appendices B.6 and B.4 of Bernstein–Lange (2012/318):
* *Pluggable Cost Algebras (B.6)*: instead of hard-coding polynomial time or a single RAM model,
  every cost proof is parameterized by an arbitrary ordered monoid `ResourceAlgebra R` (instantiated
  for query counts `Nat`, `RAMCost`, and Bernstein–Lange's `ATCost` = area × time).
* *Printer Lifting (B.4)*: any single-adversary reduction proof lifts automatically—without
  repeating the proof—to randomized adversary *printers* `Printer α` (capturing probabilistic
  precomputation / algorithm generators), yielding both expected-unsigned and overall advantage
  bounds (`b4_lift_ind_expected_unsigned` and `b4_lift_ind_overall`).

# Resource Algebras and Cost Composition

Defined in [`ConstructiveReductions/Cost/ResourceAlgebra.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Cost/ResourceAlgebra.lean).

`ResourceAlgebra R` axiomatizes sequential composition (`seq`), unit cost (`zero`), and a preorder
(`le`) respecting monotonicity. `CostModel OpI O_I R` assigns costs to oracle calls, randomness
draws, primitive operations, and state reads/writes. `AdversaryCostLe` and `ReductionCostLe` inductively bound
worst-case resource consumption across every execution path, and `oracleReduction_costBound` /
`reductionFamily_combine_costBound` compose costs automatically across reductions and multi-branch
families.

{docstring ResourceAlgebra}

{docstring RAMCost}

{docstring ATCost}

{docstring ATCost.product}

{docstring ATCost.product_mono}

{docstring CostModel}

{docstring AdversaryCostLe}

{docstring ReductionCostLe}

{docstring oracleReduction_costBound}

{docstring reductionFamily_combine_costBound}

# Memory Tightness and Peak State Footprint

Defined in [`ConstructiveReductions/Cost/ResourceAlgebra.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Cost/ResourceAlgebra.lean).

To capture Bernstein–Lange's *memory-tightness* criterion (distinguishing $O(1)$-state reductions from
$O(q)$ lazy-table reductions inside `ATCost`), `StateFootprint` assigns word-count footprints to
standard reduction state types, `ReductionStateSafe` inductively verifies that every `.setState`
write stays within a peak word bound, and `OracleReduction.PeakStateLe` /
`OracleReduction.PeakStateLeBounded` certify unbounded and query-bounded peak memory across
`liftAdversary`. `ATCost.withMemory` bills persistent silicon memory area (`cellArea * peakMem`)
monotonically into `ATCost`.

{docstring ATCost.withMemory}

{docstring ATCost.withMemory_mono}

{docstring StateFootprint}

{docstring StateShape}

{docstring StateShape.toType}

{docstring StateShape.words}

{docstring AdversaryOutputPred}

{docstring ReductionStateSafe}

{docstring OracleReduction.PeakStateLe}

{docstring OracleReduction.PeakStateLe.liftAdversary_safe}

{docstring OracleReduction.PeakStateLeBounded}

{docstring OracleReduction.PeakStateLeBounded.liftAdversary_safe}

# Randomized Printer Lifting

Defined in [`ConstructiveReductions/Cost/ConstructivityB4.lean`](https://github.com/ma2bd/constructive-reductions/blob/main/ConstructiveReductions/Cost/ConstructivityB4.lean) (Bernstein–Lange Appendix B.4).

In Bernstein–Lange Appendix B.4, an attack is a randomized *printer* `B : Printer (AdversaryComp Op O Bool)`
that draws a distribution over concrete adversaries (modeling precomputation, random choices, or
non-uniform hints produced by an explicit generator). Given any compiled reduction `R`, applying
`Printer.mapReduction B R` yields a printer for the underlying assumption with zero loss of
constructivity!

{docstring Printer}

{docstring Printer.mapReduction}

{docstring b4ExpectedUnsignedAdvantage}

{docstring b4OverallAdvantage}

{docstring b4WinProbability}

{docstring b4_lift_ind_expected_unsigned}

{docstring b4_lift_ind_overall}
