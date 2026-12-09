import ConstructiveCrypto.Comp.Rand

/-!
# Stateful Oracles, Effect Signatures, and Semantic Evaluation

Defines:
- `RState S α`: the stateful exact rational distribution monad `StateT S Dist α`.
- `OracleImpl O`: a stateful probabilistic oracle implementation.
- `AdvI` / `AdvSpec`: effects available to adversaries and reduction initializers
  (oracle queries + computable randomness + cost-tracked primitive operations `Op`).
- `RedI` / `RedSpec`: effects available to stateful reduction query handlers.
- `OpEval Op`: a pure computable evaluator for primitive operations `Op`.
-/

namespace ConstructiveCrypto

/-- Stateful probabilistic monad over exact rational distributions `Dist`. -/
abbrev RState (S : Type) (α : Type) : Type := StateT S Dist α

namespace RState

/-- Pure state-reading action. -/
@[inline] def get {S : Type} : RState S S := StateT.get

/-- Pure state-writing action. -/
@[inline] def set {S : Type} (s : S) : RState S Unit := StateT.set s

/-- Pure state-modifying action. -/
@[inline] def modify {S : Type} (f : S → S) : RState S Unit := fun s => Dist.pure ((), f s)

/-- Lift a `Dist α` into `RState S α` without modifying state. -/
@[inline] def liftDist {S α : Type} (d : Dist α) : RState S α :=
  fun s => d.map (fun a => (a, s))

/-- Sample uniformly from `Fin n` inside `RState`. -/
@[inline] def sampleFin {S : Type} (n : Nat) (hn : 0 < n) : RState S (Fin n) :=
  liftDist (Dist.uniformFin n hn)

/-- Sample uniformly from any `ComputableSample α` inside `RState`. -/
@[inline] def sample {S α : Type} [ComputableSample α] : RState S α :=
  liftDist (ComputableSample.uniformDist α)

@[simp] theorem run_pure {S α : Type} (a : α) (s : S) :
    (pure a : RState S α).run s = Dist.pure (a, s) := rfl

@[simp] theorem run_bind {S α β : Type} (m : RState S α) (f : α → RState S β) (s : S) :
    (m >>= f).run s = (m.run s).bind (fun p => (f p.1).run p.2) := rfl

@[simp] theorem run_map {S α β : Type} (f : α → β) (m : RState S α) (s : S) :
    (f <$> m).run s = (m.run s).map (fun p => (f p.1, p.2)) := rfl

@[simp] theorem run_get {S : Type} (s : S) :
    (RState.get : RState S S).run s = Dist.pure (s, s) := rfl

@[simp] theorem run_set {S : Type} (s' s : S) :
    (RState.set s' : RState S Unit).run s = Dist.pure ((), s') := rfl

@[simp] theorem run_modify {S : Type} (f : S → S) (s : S) :
    (RState.modify f : RState S Unit).run s = Dist.pure ((), f s) := rfl

@[simp] theorem run_liftDist {S α : Type} (d : Dist α) (s : S) :
    (RState.liftDist d : RState S α).run s = d.map (fun a => (a, s)) := rfl

end RState

/-- A stateful probabilistic oracle implementation for specification `O`. -/
structure OracleImpl {I : Type} (O : OracleSpec I) : Type 1 where
  /-- Internal state type maintained across oracle calls. -/
  stateType    : Type
  /-- Initial distribution over oracle states. -/
  initialState : Dist stateType
  /-- Stateful probabilistic query handler for each query `q : I`. -/
  queries      : Comp.QueryImpl O (RState stateType)

/-- Pure computable evaluator for a typed primitive operation interface `Op`. -/
abbrev OpEval {OpI : Type} (Op : OracleSpec OpI) : Type := (p : OpI) → Op p

/-- Empty operation evaluator for `EmptySpec`. -/
def EmptyOpEval : OpEval EmptySpec := fun e => Empty.elim e

/-- Effects available to an adversary or reduction initializer:
underlying oracle queries, explicit finite randomness, and typed primitive operations. -/
inductive AdvI (OpI O_I : Type) : Type where
  /-- Issue an oracle query `q : O_I`. -/
  | oracle (q : O_I)
  /-- Draw explicit finite randomness `r : RandOp`. -/
  | rand   (r : RandOp)
  /-- Invoke a cost-tracked primitive operation `p : OpI`. -/
  | op     (p : OpI)

/-- Oracle specification for `AdvI`. -/
def AdvSpec {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) :
    OracleSpec (AdvI OpI O_I)
  | .oracle q => O q
  | .rand r   => RandSpec r
  | .op p     => Op p

/-- Query-counting filter for `AdvI`: counts ONLY `.oracle` calls (not `.rand` or `.op`). -/
def AdvI.isOracle {OpI O_I : Type} : AdvI OpI O_I → Bool
  | .oracle _ => true
  | .rand _   => false
  | .op _     => false

/-- Computable adversary program over operation suite `Op` and oracle `O`. -/
abbrev AdvComp {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (Out : Type) : Type :=
  Comp (AdvSpec Op O) Out

/-- Query-bound predicate for adversaries: counts only `.oracle` queries. -/
abbrev AdvQueryLe {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (q : ENat) (A : AdvComp Op O Out) : Prop :=
  Comp.QueryLe AdvI.isOracle q A

namespace AdvComp

/-- Issue an oracle query from an adversary or reduction initializer. -/
@[inline] def query {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (q : O_I) : AdvComp Op O (O q) :=
  Comp.query (AdvI.oracle q)

/-- Sample uniformly from `Fin n` in an adversary or reduction initializer. -/
@[inline] def sampleFin {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (n : Nat) (hn : 0 < n) : AdvComp Op O (Fin n) :=
  Comp.query (AdvI.rand (.uniformFin n hn))

/-- Sample uniformly from any `ComputableSample α` in an adversary or reduction initializer. -/
@[inline] def sample {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (α : Type) [s : ComputableSample α] : AdvComp Op O α :=
  (sampleFin s.card s.card_pos).map s.decode

/-- Invoke a cost-tracked primitive operation in an adversary or reduction initializer. -/
@[inline] def op {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (p : OpI) : AdvComp Op O (Op p) :=
  Comp.query (AdvI.op p)

/-- Lift `impl.queries` to handle `AdvSpec Op O` inside `RState impl.stateType`. -/
def liftImpl {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (evalOp : OpEval Op) {S : Type} (impl : Comp.QueryImpl O (RState S)) :
    Comp.QueryImpl (AdvSpec Op O) (RState S)
  | .oracle q => impl q
  | .rand r   => RState.liftDist (RandSpec.toDist r)
  | .op p     => pure (evalOp p)

/-- Semantically run `A` against oracle `o`, returning the joint distribution over
`(output, finalOracleState)`. -/
def runWithState {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (evalOp : OpEval Op) (A : AdvComp Op O Out) (o : OracleImpl O) :
    Dist (Out × o.stateType) :=
  o.initialState.bind fun s₀ => (Comp.simulate (liftImpl evalOp o.queries) A).run s₀

/-- Semantically run `A` against oracle `o`, returning the output distribution `Dist Out`. -/
def run {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (evalOp : OpEval Op) (A : AdvComp Op O Out) (o : OracleImpl O) :
    Dist Out :=
  (runWithState evalOp A o).map Prod.fst

/-- Executable runner for `AdvComp` using `StdGen` and an executable oracle handler. -/
def exec {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (evalOp : OpEval Op) {S : Type}
    (oQueries : Comp.QueryImpl O (StateT S (StateM StdGen)))
    (A : AdvComp Op O Out) : StateT S (StateM StdGen) Out :=
  Comp.simulate (fun
    | .oracle q => oQueries q
    | .rand r   => StateT.lift (RandSpec.toStdGen r)
    | .op p     => pure (evalOp p)) A

end AdvComp

/-- Effects available to a stateful reduction query handler:
inner oracle queries, explicit finite randomness, typed primitive ops, and local state. -/
inductive RedI (OpI O_I S : Type) : Type where
  /-- Issue an inner oracle query `q : O_I`. -/
  | oracle   (q : O_I)
  /-- Draw explicit finite randomness `r : RandOp`. -/
  | rand     (r : RandOp)
  /-- Invoke a cost-tracked primitive operation `p : OpI`. -/
  | op       (p : OpI)
  /-- Read the reduction's local state `S`. -/
  | getState
  /-- Overwrite the reduction's local state with `s : S`. -/
  | setState (s : S)

/-- Oracle specification for `RedI`. -/
def RedSpec {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (S : Type) :
    OracleSpec (RedI OpI O_I S)
  | .oracle q   => O q
  | .rand r     => RandSpec r
  | .op p       => Op p
  | .getState   => S
  | .setState _ => Unit

/-- Query-counting filter for `RedI`: counts ONLY inner `.oracle` calls. -/
def RedI.isOracle {OpI O_I S : Type} : RedI OpI O_I S → Bool
  | .oracle _ => true
  | _         => false

/-- Computable reduction query handler program. -/
abbrev RedComp {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (S Out : Type) : Type :=
  Comp (RedSpec Op O S) Out

namespace RedComp

/-- Issue an inner oracle query from a reduction handler. -/
@[inline] def query {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (q : O_I) : RedComp Op O S (O q) :=
  Comp.query (RedI.oracle q)

/-- Sample uniformly from `Fin n` in a reduction handler. -/
@[inline] def sampleFin {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (n : Nat) (hn : 0 < n) : RedComp Op O S (Fin n) :=
  Comp.query (RedI.rand (.uniformFin n hn))

/-- Sample uniformly from any `ComputableSample α` in a reduction handler. -/
@[inline] def sample {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (α : Type) [s : ComputableSample α] : RedComp Op O S α :=
  (sampleFin s.card s.card_pos).map s.decode

/-- Invoke a cost-tracked primitive operation in a reduction handler. -/
@[inline] def op {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (p : OpI) : RedComp Op O S (Op p) :=
  Comp.query (RedI.op p)

/-- Read the reduction's local internal state. -/
@[inline] def get {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type} :
    RedComp Op O S S :=
  Comp.query RedI.getState

/-- Write the reduction's local internal state. -/
@[inline] def set {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (s : S) : RedComp Op O S Unit :=
  Comp.query (RedI.setState s)

/-- Modify the reduction's local internal state. -/
@[inline] def modify {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (f : S → S) : RedComp Op O S Unit := do
  let s ← get
  set (f s)

/-- Lift an `AdvComp` into a `RedComp` (ignoring local state). -/
def liftAdv {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S Out : Type} :
    AdvComp Op O Out → RedComp Op O S Out
  | .pure a => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => liftAdv (k r))
  | .call (.rand r) k   => .call (.rand r) (fun x => liftAdv (k x))
  | .call (.op p) k     => .call (.op p) (fun y => liftAdv (k y))

end RedComp

end ConstructiveCrypto
