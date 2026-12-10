import ConstructiveCrypto
import Lean

/-!
# ConstructiveCrypto Axiom & Constructivity Audit

Run with: `lake env lean Audit.lean`

Verifies two invariants across the entire library:
1. **Zero unsound / incomplete axioms everywhere**: no `sorryAx`, `Lean.ofReduceBool`,
   or `Lean.trustCompiler` anywhere in `ConstructiveCrypto.*`.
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
  [ ``ConstructiveCrypto.OracleReduction.identity
  , ``ConstructiveCrypto.OracleReduction.stateless
  , ``ConstructiveCrypto.OracleReduction.liftAdversary
  , ``ConstructiveCrypto.OracleReduction.lowerState
  , ``ConstructiveCrypto.OracleReduction.applyToAdversaryWithState
  , ``ConstructiveCrypto.OracleReduction.applyToAdversary
  , ``ConstructiveCrypto.OracleReduction.mapState
  , ``ConstructiveCrypto.OracleReduction.liftStateRight
  , ``ConstructiveCrypto.OracleReduction.liftReductionThrough
  , ``ConstructiveCrypto.OracleReduction.compose
  , ``ConstructiveCrypto.OracleReduction.frameRight
  , ``ConstructiveCrypto.OracleReduction.frameLeft
  , ``ConstructiveCrypto.OracleReduction.liftAdvLeft
  , ``ConstructiveCrypto.OracleReduction.liftAdvRight
  , ``ConstructiveCrypto.OracleReduction.liftRedLeft
  , ``ConstructiveCrypto.OracleReduction.liftRedRight
  , ``ConstructiveCrypto.OracleReduction.parLeft
  , ``ConstructiveCrypto.OracleReduction.parRight
  , ``ConstructiveCrypto.OracleReduction.liftStateLeft
  , ``ConstructiveCrypto.OracleReduction.par
  ]

private def isConstructiveTarget (n : Name) : Bool :=
  let s := n.toString
  syntacticOracleReductionNames.contains n ||
  n == ``ConstructiveCrypto.AdversaryComp.exec ||
  s.startsWith "ConstructiveCrypto.Comp." ||
  s.startsWith "ConstructiveCrypto.OrientedReduction." ||
  s.startsWith "ConstructiveCrypto.WinReduction." ||
  s.startsWith "ConstructiveCrypto.ReductionFamily." ||
  s.startsWith "ConstructiveCrypto.WinReductionFamily." ||
  s.endsWith "_red" ||
  n == ``ConstructiveCrypto.feistel3OpCombined ||
  n == ``ConstructiveCrypto.feistel3OpRed1 ||
  n == ``ConstructiveCrypto.feistel3OpRed2 ||
  n == ``ConstructiveCrypto.feistel3OpRed3 ||
  n == ``ConstructiveCrypto.ddhTightParamCombined ||
  n == ``ConstructiveCrypto.ddhTightZeroMemParamCombined ||
  n == ``ConstructiveCrypto.ddhHybridParamCombined ||
  n == ``ConstructiveCrypto.ddhTightParamRed ||
  n == ``ConstructiveCrypto.ddhTightZeroMemParamRed ||
  n == ``ConstructiveCrypto.ddhHybridParamStepRed ||
  n == ``ConstructiveCrypto.elGamalParamScheme ||
  n == ``ConstructiveCrypto.Examples.feistel3_red1 ||
  n == ``ConstructiveCrypto.Examples.feistel3_red2 ||
  n == ``ConstructiveCrypto.Examples.feistel3_red3 ||
  n == ``ConstructiveCrypto.Examples.ddhTightRerandRed ||
  n == ``ConstructiveCrypto.Examples.prfPadRed ||
  n == ``ConstructiveCrypto.Examples.ddhToHashedElGamalROMRed ||
  n == ``ConstructiveCrypto.Examples.multiUserHybridStepRed ||
  n == ``ConstructiveCrypto.liftEmptyToAdversary ||
  n == ``ConstructiveCrypto.liftEmptyToReduction ||
  n == ``ConstructiveCrypto.ComputableOracleImpl.par ||
  n == ``ConstructiveCrypto.Examples.authChannelComputable ||
  n == ``ConstructiveCrypto.Examples.dhKEProtocol ||
  n == ``ConstructiveCrypto.Examples.dhKESimulator ||
  n == ``ConstructiveCrypto.Examples.ddhToKERed ||
  n == ``ConstructiveCrypto.Examples.otpProtocol ||
  n == ``ConstructiveCrypto.Examples.otpProtocolExt ||
  n == ``ConstructiveCrypto.Examples.otpSimulator ||
  n == ``ConstructiveCrypto.Examples.dhKESimulatorLifted ||
  n == ``ConstructiveCrypto.Examples.dhSecChannelProtocol ||
  n == ``ConstructiveCrypto.Examples.dhSecChannelSimulator

#eval show CoreM Unit from do
  let env ← getEnv
  let mut checkedAll : Nat := 0
  let mut checkedConstructive : Nat := 0
  let mut globalFailures : Array (Name × List Name) := #[]
  let mut constructiveFailures : Array (Name × List Name) := #[]
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    if s.startsWith "ConstructiveCrypto." && !name.isInternal then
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
