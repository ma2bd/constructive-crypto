import ConstructiveReductions.Comp.Rand

/-!
# Stateful Oracles, Effect Signatures, and Semantic Evaluation

Defines:
- `RandState S α`: the stateful exact rational distribution monad `StateT S Dist α`.
- `OracleImpl O`: a stateful probabilistic oracle implementation.
- `AdversaryEffect` / `AdversarySpec`: effects available to adversaries and reduction initializers
  (oracle queries + computable randomness + cost-tracked primitive operations `Op`).
- `ReductionEffect` / `ReductionSpec`: effects available to stateful reduction query handlers.
- `OpEval Op`: a pure computable evaluator for primitive operations `Op`.
-/

namespace ConstructiveReductions

/-- Stateful probabilistic monad over exact rational distributions `Dist`. -/
abbrev RandState (S : Type) (α : Type) : Type := StateT S Dist α

namespace RandState

/-- Pure state-reading action. -/
@[inline] def get {S : Type} : RandState S S := StateT.get

/-- Pure state-writing action. -/
@[inline] def set {S : Type} (s : S) : RandState S Unit := StateT.set s

/-- Pure state-modifying action. -/
@[inline] def modify {S : Type} (f : S → S) : RandState S Unit := fun s => Dist.pure ((), f s)

/-- Lift a `Dist α` into `RandState S α` without modifying state. -/
@[inline] def liftDist {S α : Type} (d : Dist α) : RandState S α :=
  fun s => d.map (fun a => (a, s))

/-- Sample uniformly from `Fin n` inside `RandState`. -/
@[inline] def sampleFin {S : Type} (n : Nat) (hn : 0 < n) : RandState S (Fin n) :=
  liftDist (Dist.uniformFin n hn)

/-- Sample uniformly from any `ComputableSample α` inside `RandState`. -/
@[inline] def sample {S α : Type} [ComputableSample α] : RandState S α :=
  liftDist (ComputableSample.uniformDist α)

@[simp] theorem run_pure {S α : Type} (a : α) (s : S) :
    (pure a : RandState S α).run s = Dist.pure (a, s) := rfl

@[simp] theorem run_bind {S α β : Type} (m : RandState S α) (f : α → RandState S β) (s : S) :
    (m >>= f).run s = (m.run s).bind (fun p => (f p.1).run p.2) := rfl

@[simp] theorem run_map {S α β : Type} (f : α → β) (m : RandState S α) (s : S) :
    (f <$> m).run s = (m.run s).map (fun p => (f p.1, p.2)) := rfl

@[simp] theorem run_get {S : Type} (s : S) :
    (RandState.get : RandState S S).run s = Dist.pure (s, s) := rfl

@[simp] theorem run_set {S : Type} (s' s : S) :
    (RandState.set s' : RandState S Unit).run s = Dist.pure ((), s') := rfl

@[simp] theorem run_modify {S : Type} (f : S → S) (s : S) :
    (RandState.modify f : RandState S Unit).run s = Dist.pure ((), f s) := rfl

@[simp] theorem run_liftDist {S α : Type} (d : Dist α) (s : S) :
    (RandState.liftDist d : RandState S α).run s = d.map (fun a => (a, s)) := rfl

end RandState

/-- A stateful probabilistic oracle implementation for specification `O`. -/
structure OracleImpl {I : Type} (O : OracleSpec I) : Type 1 where
  /-- Internal state type maintained across oracle calls. -/
  stateType    : Type
  /-- Initial distribution over oracle states. -/
  initialState : Dist stateType
  /-- Stateful probabilistic query handler for each query `q : I`. -/
  queries      : Comp.QueryImpl O (RandState stateType)

/-- Build a stateless `OracleImpl` (state type `Unit`, pure initial state). -/
def OracleImpl.stateless {I : Type} (O : OracleSpec I)
    (queries : (q : I) → Dist (O q)) : OracleImpl O where
  stateType := Unit
  initialState := Dist.pure ()
  queries q _ := (queries q).map (fun r => (r, ()))

/-- Pure computable evaluator for a typed primitive operation interface `Op`. -/
abbrev OpEval {OpI : Type} (Op : OracleSpec OpI) : Type := (p : OpI) → Op p

/-- Empty operation evaluator for `EmptySpec`. -/
def EmptyOpEval : OpEval EmptySpec := fun e => Empty.elim e

/-- Effects available to an adversary or reduction initializer:
underlying oracle queries, explicit finite randomness, and typed primitive operations. -/
inductive AdversaryEffect (OpI O_I : Type) : Type where
  /-- Issue an oracle query `q : O_I`. -/
  | oracle (q : O_I)
  /-- Draw explicit finite randomness `r : RandOp`. -/
  | rand   (r : RandOp)
  /-- Invoke a cost-tracked primitive operation `p : OpI`. -/
  | op     (p : OpI)

/-- Oracle specification for `AdversaryEffect`. -/
def AdversarySpec {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) :
    OracleSpec (AdversaryEffect OpI O_I)
  | .oracle q => O q
  | .rand r   => RandSpec r
  | .op p     => Op p

/-- Query-counting filter for `AdversaryEffect`: counts ONLY `.oracle` calls (not `.rand` or `.op`). -/
def AdversaryEffect.isOracle {OpI O_I : Type} : AdversaryEffect OpI O_I → Bool
  | .oracle _ => true
  | .rand _   => false
  | .op _     => false

/-- Computable adversary program over operation suite `Op` and oracle `O`. -/
abbrev AdversaryComp {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (Out : Type) : Type :=
  Comp (AdversarySpec Op O) Out

/-- Query-bound predicate for adversaries: counts only `.oracle` queries. -/
abbrev AdversaryQueryLe {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (q : ENat) (A : AdversaryComp Op O Out) : Prop :=
  Comp.QueryLe AdversaryEffect.isOracle q A

namespace AdversaryComp

/-- Issue an oracle query from an adversary or reduction initializer. -/
@[inline] def query {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (q : O_I) : AdversaryComp Op O (O q) :=
  Comp.query (AdversaryEffect.oracle q)

/-- Sample uniformly from `Fin n` in an adversary or reduction initializer. -/
@[inline] def sampleFin {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (n : Nat) (hn : 0 < n) : AdversaryComp Op O (Fin n) :=
  Comp.query (AdversaryEffect.rand (.uniformFin n hn))

/-- Sample uniformly from any `ComputableSample α` in an adversary or reduction initializer. -/
@[inline] def sample {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (α : Type) [s : ComputableSample α] : AdversaryComp Op O α :=
  Comp.call (.rand (.uniformFin s.card s.card_pos)) (fun i => Comp.pure (s.decode i))

/-- Invoke a cost-tracked primitive operation in an adversary or reduction initializer. -/
@[inline] def op {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (p : OpI) : AdversaryComp Op O (Op p) :=
  Comp.query (AdversaryEffect.op p)

/-- Lift `impl.queries` to handle `AdversarySpec Op O` inside `RandState impl.stateType`. -/
def liftImpl {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I}
    (evalOp : OpEval Op) {S : Type} (impl : Comp.QueryImpl O (RandState S)) :
    Comp.QueryImpl (AdversarySpec Op O) (RandState S)
  | .oracle q => impl q
  | .rand r   => RandState.liftDist (RandSpec.toDist r)
  | .op p     => pure (evalOp p)

/-- Semantically run `A` against oracle `o`, returning the joint distribution over
`(output, finalOracleState)`. -/
def runWithState {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (evalOp : OpEval Op) (A : AdversaryComp Op O Out) (o : OracleImpl O) :
    Dist (Out × o.stateType) :=
  o.initialState.bind fun s₀ => (Comp.simulate (liftImpl evalOp o.queries) A).run s₀

/-- Semantically run `A` against oracle `o`, returning the output distribution `Dist Out`. -/
def run {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (evalOp : OpEval Op) (A : AdversaryComp Op O Out) (o : OracleImpl O) :
    Dist Out :=
  (runWithState evalOp A o).map Prod.fst

/-- Executable runner for `AdversaryComp` using `StdGen` and an executable oracle handler. -/
def exec {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {Out : Type}
    (evalOp : OpEval Op) {S : Type}
    (oQueries : Comp.QueryImpl O (StateT S (StateM StdGen)))
    (A : AdversaryComp Op O Out) : StateT S (StateM StdGen) Out :=
  Comp.simulate (fun
    | .oracle q => oQueries q
    | .rand r   => StateT.lift (RandSpec.toStdGen r)
    | .op p     => pure (evalOp p)) A

end AdversaryComp

/-- Effects available to a stateful reduction query handler:
inner oracle queries, explicit finite randomness, typed primitive ops, and local state. -/
inductive ReductionEffect (OpI O_I S : Type) : Type where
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

/-- Oracle specification for `ReductionEffect`. -/
def ReductionSpec {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (S : Type) :
    OracleSpec (ReductionEffect OpI O_I S)
  | .oracle q   => O q
  | .rand r     => RandSpec r
  | .op p       => Op p
  | .getState   => S
  | .setState _ => Unit

/-- Query-counting filter for `ReductionEffect`: counts ONLY inner `.oracle` calls. -/
def ReductionEffect.isOracle {OpI O_I S : Type} : ReductionEffect OpI O_I S → Bool
  | .oracle _ => true
  | _         => false

/-- Computable reduction query handler program. -/
abbrev ReductionComp {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (S Out : Type) : Type :=
  Comp (ReductionSpec Op O S) Out

namespace ReductionComp

/-- Issue an inner oracle query from a reduction handler. -/
@[inline] def query {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (q : O_I) : ReductionComp Op O S (O q) :=
  Comp.query (ReductionEffect.oracle q)

/-- Sample uniformly from `Fin n` in a reduction handler. -/
@[inline] def sampleFin {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (n : Nat) (hn : 0 < n) : ReductionComp Op O S (Fin n) :=
  Comp.query (ReductionEffect.rand (.uniformFin n hn))

/-- Sample uniformly from any `ComputableSample α` in a reduction handler. -/
@[inline] def sample {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (α : Type) [s : ComputableSample α] : ReductionComp Op O S α :=
  Comp.call (.rand (.uniformFin s.card s.card_pos)) (fun i => Comp.pure (s.decode i))

/-- Invoke a cost-tracked primitive operation in a reduction handler. -/
@[inline] def op {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (p : OpI) : ReductionComp Op O S (Op p) :=
  Comp.query (ReductionEffect.op p)

/-- Read the reduction's local internal state. -/
@[inline] def get {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type} :
    ReductionComp Op O S S :=
  Comp.query ReductionEffect.getState

/-- Write the reduction's local internal state. -/
@[inline] def set {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (s : S) : ReductionComp Op O S Unit :=
  Comp.query (ReductionEffect.setState s)

/-- Modify the reduction's local internal state. -/
@[inline] def modify {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S : Type}
    (f : S → S) : ReductionComp Op O S Unit := do
  let s ← get
  set (f s)

/-- Lift an `AdversaryComp` into a `ReductionComp` (ignoring local state). -/
def liftAdversary {OpI O_I : Type} {Op : OracleSpec OpI} {O : OracleSpec O_I} {S Out : Type} :
    AdversaryComp Op O Out → ReductionComp Op O S Out
  | .pure a => .pure a
  | .call (.oracle q) k => .call (.oracle q) (fun r => liftAdversary (k r))
  | .call (.rand r) k   => .call (.rand r) (fun x => liftAdversary (k x))
  | .call (.op p) k     => .call (.op p) (fun y => liftAdversary (k y))

end ReductionComp

end ConstructiveReductions
