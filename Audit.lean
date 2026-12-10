import ConstructiveReductions
import Lean

/-!
# ConstructiveReductions Axiom & Constructivity Audit

Run with: `lake env lean Audit.lean`

Verifies two invariants across the entire library:
1. **Zero unsound / incomplete axioms everywhere**: no `sorryAx`, `Lean.ofReduceBool`,
   or `Lean.trustCompiler` anywhere in `ConstructiveReductions.*`.
2. **Zero `Classical.choice` in the executable reduction layer**: every syntactic program
   and reduction combinator (`Comp`, `AdversaryComp.exec`, `OracleReduction` syntactic combinators,
   `OrientedReduction`, `WinReduction`, `ReductionFamily`, `WinReductionFamily`, `combine`, and every
   standalone extracted reduction `*_red`) depends on ZERO `Classical.choice`.
   (Note: Lean 4 core's `Rat.add` used inside semantic `Dist` expectations uses `Classical.choice`
   internally for `coprime` proofs; keeping all executable reduction code in the syntactic `Comp`
   layer guarantees that extracted attack programs are 100% choice-free!)
-/

open Lean

private def forbiddenGlobal : List Name :=
  [``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

private def forbiddenConstructive : List Name :=
  [``Classical.choice, ``sorryAx, `Lean.ofReduceBool, `Lean.trustCompiler]

private def syntacticOracleReductionNames : List Name :=
  [ ``ConstructiveReductions.OracleReduction.identity
  , ``ConstructiveReductions.OracleReduction.stateless
  , ``ConstructiveReductions.OracleReduction.liftAdversary
  , ``ConstructiveReductions.OracleReduction.lowerState
  , ``ConstructiveReductions.OracleReduction.applyToAdversaryWithState
  , ``ConstructiveReductions.OracleReduction.applyToAdversary
  , ``ConstructiveReductions.OracleReduction.mapState
  , ``ConstructiveReductions.OracleReduction.liftStateRight
  , ``ConstructiveReductions.OracleReduction.liftReductionThrough
  , ``ConstructiveReductions.OracleReduction.compose
  , ``ConstructiveReductions.OracleReduction.frameRight
  , ``ConstructiveReductions.OracleReduction.frameLeft
  , ``ConstructiveReductions.OracleReduction.liftAdvLeft
  , ``ConstructiveReductions.OracleReduction.liftAdvRight
  , ``ConstructiveReductions.OracleReduction.liftRedLeft
  , ``ConstructiveReductions.OracleReduction.liftRedRight
  , ``ConstructiveReductions.OracleReduction.parLeft
  , ``ConstructiveReductions.OracleReduction.parRight
  , ``ConstructiveReductions.OracleReduction.liftStateLeft
  , ``ConstructiveReductions.OracleReduction.par
  ]

private def isConstructiveTarget (n : Name) : Bool :=
  let s := n.toString
  syntacticOracleReductionNames.contains n ||
  n == ``ConstructiveReductions.AdversaryComp.exec ||
  s.startsWith "ConstructiveReductions.Comp." ||
  s.startsWith "ConstructiveReductions.OrientedReduction." ||
  s.startsWith "ConstructiveReductions.WinReduction." ||
  s.startsWith "ConstructiveReductions.ReductionFamily." ||
  s.startsWith "ConstructiveReductions.WinReductionFamily." ||
  s.endsWith "_red" ||
  n == ``ConstructiveReductions.feistel3OpCombined ||
  n == ``ConstructiveReductions.feistel3OpRed1 ||
  n == ``ConstructiveReductions.feistel3OpRed2 ||
  n == ``ConstructiveReductions.feistel3OpRed3 ||
  n == ``ConstructiveReductions.ddhTightParamCombined ||
  n == ``ConstructiveReductions.ddhTightZeroMemParamCombined ||
  n == ``ConstructiveReductions.ddhHybridParamCombined ||
  n == ``ConstructiveReductions.ddhTightParamRed ||
  n == ``ConstructiveReductions.ddhTightZeroMemParamRed ||
  n == ``ConstructiveReductions.ddhHybridParamStepRed ||
  n == ``ConstructiveReductions.elGamalParamScheme ||
  n == ``ConstructiveReductions.Examples.feistel3_red1 ||
  n == ``ConstructiveReductions.Examples.feistel3_red2 ||
  n == ``ConstructiveReductions.Examples.feistel3_red3 ||
  n == ``ConstructiveReductions.Examples.ddhTightRerandRed ||
  n == ``ConstructiveReductions.Examples.prfPadRed ||
  n == ``ConstructiveReductions.Examples.ddhToHashedElGamalROMRed ||
  n == ``ConstructiveReductions.Examples.multiUserHybridStepRed ||
  n == ``ConstructiveReductions.liftEmptyToAdversary ||
  n == ``ConstructiveReductions.liftEmptyToReduction ||
  n == ``ConstructiveReductions.ComputableOracleImpl.par ||
  n == ``ConstructiveReductions.Examples.authChannelComputable ||
  n == ``ConstructiveReductions.Examples.dhKEProtocol ||
  n == ``ConstructiveReductions.Examples.dhKESimulator ||
  n == ``ConstructiveReductions.Examples.ddhToKERed ||
  n == ``ConstructiveReductions.Examples.otpProtocol ||
  n == ``ConstructiveReductions.Examples.otpProtocolExt ||
  n == ``ConstructiveReductions.Examples.otpSimulator ||
  n == ``ConstructiveReductions.Examples.dhKESimulatorLifted ||
  n == ``ConstructiveReductions.Examples.dhSecChannelProtocol ||
  n == ``ConstructiveReductions.Examples.dhSecChannelSimulator

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checkedAll : Nat := 0
  let mut checkedConstructive : Nat := 0
  let mut globalFailures : Array (Name × List Name) := #[]
  let mut constructiveFailures : Array (Name × List Name) := #[]
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    if s.startsWith "ConstructiveReductions." && !name.isInternal then
      checkedAll := checkedAll + 1
      let axioms := (← Lean.collectAxioms name).toList
      let badGlobal := axioms.filter (fun ax => forbiddenGlobal.contains ax)
      if !badGlobal.isEmpty then
        globalFailures := globalFailures.push (name, badGlobal)
      if isConstructiveTarget name then
        match cinfo with
        | .defnInfo _ =>
          checkedConstructive := checkedConstructive + 1
          let badC := axioms.filter (fun ax => forbiddenConstructive.contains ax)
          if !badC.isEmpty then
            constructiveFailures := constructiveFailures.push (name, badC)
        | _ => pure ()
  if !globalFailures.isEmpty then
    let msg := globalFailures.toList.map (fun (n, axs) => s!"  {n}: {axs}")
    throwError "Global axiom audit FAILED ({globalFailures.size} failures):\n{String.intercalate "\n" msg}"
  if !constructiveFailures.isEmpty then
    let msg := constructiveFailures.toList.map (fun (n, axs) => s!"  {n}: {axs}")
    throwError "Constructivity audit FAILED ({constructiveFailures.size} failures):\n{String.intercalate "\n" msg}"
  IO.println s!"Audit PASSED: {checkedAll} declarations checked (0 sorryAx/ofReduceBool/trustCompiler); {checkedConstructive} executable reduction definitions checked (0 Classical.choice)."
