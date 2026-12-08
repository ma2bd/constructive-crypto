# Constructive Crypto in Lean 4: Architecture & Design

A Lean 4 framework for **constructive, black-box reduction proofs in cryptography**, inspired by **Bernstein & Lange (ePrint 2012/318, Appendices B.4, B.6, and B.7)** and targeting full feature parity with **[Hopscotch](https://github.com/ravst/Hopscotch)** (*Game Hopping in Lean*).

---

## 1. Motivation & Design Principles

### 1.1 The Gap Between Hopscotch and Constructive Reductions

Hopscotch proves computational soundness for syntactic game-hopping proofs (`IndistinguishableI : Type 1`) by extracting per-assumption reduction lists (`assumptionCounting`) and combining them into a random-index hybrid reduction. However, Hopscotch is **not constructive** in the sense of Bernstein & Lange (2012/318):

| Dimension | Hopscotch | Constructive Crypto (This Design) |
|---|---|---|
| **Program syntax** | `noncomputable`: embeds Mathlib `PMF α` directly in `withPMFSpec` | **100% computable** `Type 0` free monad over explicit finite randomness (`uniformFin`) + typed primitive ops (`OpSpec`) |
| **`Classical.choice` safety** | Uses `Classical.choice` in `reduction_combiner_list`, `addToStateG`, and `assumptionCounting` | **Zero `Classical.choice`** in extracted reduction programs (enforced by compiler + `#audit_constructive`) |
| **Multi-assumption & `symm`** | Two lists `(posList, negList)` per assumption with subtraction in `advBound` | Single **oriented** reduction $R_i$ per assumption $A_i$ (handling `symm` via output-bit negation `!b`) with positive weight $w_i \in \mathbb{N}$ |
| **Security notions** | 2-oracle indistinguishability (`IndGame`) only | Unified **`IndGame` + `WinGame`** (search, forgery, fixed-function collision resistance) |
| **Hop types** | Exact `ObsEq` and `ObsEqBounded` (distance $0$) | Exact `ObsEq` + query-bounded `ObsEqBounded` + **statistical `ObsClose δ`** + **Identical-Until-Bad `untilBad`** |
| **Cost & B.4 constructivity** | Query depth (`FreeM.depth ≤ q_b`) only | **B.6 modular split**: cost-independent probability theorem + pluggable `ResourceAlgebra` (queries, randomness, RAM, NAND, AT) + **B.4 printer lifting** |
| **Non-constant hybrids (GGM)** | Flattens into runtime `List` (`List.flatten`) | Structured computable **`RedFamily`** tree with $O(1)$ / $O(\text{proof-depth})$ uniform index selection |
| **Composing query-bounded proofs** | `reduction` rule requires `none` (unbounded) inner proof | Query-aware `reduction` rule with explicit `QueryMap`, enabling automatic end-to-end proof composition |

### 1.2 How Lean 4 Dependent Types Resolve Bernstein–Lange B.4 & B.7

- **Defeating B.7 Attempts 1–5 (no non-constructive cheating):** In B.7, existential statements ("there exist reductions $B, C$") allow trivial vacuous proofs that hardcode a SHA-256 collision via the pigeonhole principle. In Lean 4, allowing `Classical.choice` inside a reduction term reproduces this exact flaw (`Classical.choose exists_collision`). By separating **computable program terms** (which cannot eliminate `Prop` into `Type` and are audited to be `Classical.choice`-free) from **semantic `Prop` proofs** (which freely use Mathlib's `PMF`, `ENNReal`, and `ℝ`), non-constructive collision smuggling is impossible.
- **Solving B.7 Attempt 6's three objections:**
  1. *Statement bloat:* A theorem is factored cleanly in **B.6 style** into an explicit named computable `ReductionBundle` and separate `AdvantageBound` / `CostBound` theorems.
  2. *Tedious composition:* A computable `substAssumption` combinator automatically composes reduction bundles, multiplying weights and summing statistical errors.
  3. *Non-constant / data-dependent hybrids (e.g., BCK cascade, GGM):* A single computable `RedFamily` parameterized by `κ : ℕ` or `q : ℕ` samples the hybrid index uniformly at runtime via `uniformFin`.
- **Supporting B.4 constructivity natively:** Because our probability theorem holds **pointwise for every adversary $A$**, wrapping any randomized "printer" algorithm $B$ (of size $\le s_B$, cost $\le c_B$) that outputs an attack $A$ into $B'_i := \text{wrapPrinter}(R_i, B)$ automatically lifts the advantage bound over $B$'s randomness by linearity of expectation.

---

## 2. Layered Architecture

```mermaid
flowchart TD
    subgraph L1["Layer 1: Computable Program Syntax (Type 0, ZERO Classical.choice)"]
        Rand["RandSpec (uniformFin)"]
        Ops["OpSpec (typed primitive ops)"]
        Prog["Comp Op O α (computable FreeM)"]
        Red["OracleReduction / OrientedReduction / WinReduction"]
        Fam["RedFamily & ReductionBundle"]
    end

    subgraph L2["Layer 2: Denotational Semantics (noncomputable, Prop-only proofs)"]
        PMF["RState S = StateT S PMF"]
        Game["Game: IndGame | WinGame"]
        Obs["ObsEq / ObsEqBounded / ObsClose δ / UntilBad"]
        Abs["State Abstraction (det, rand, bounded, upto-bad)"]
    end

    subgraph L3["Layer 3: Game-Hopping Calculus & Compilation"]
        Tree["ProofTree (Ind & Win chains, longSequence, untilBad)"]
        Comp["compile : ProofTree → ReductionBundle (computable)"]
        Sub["substAssumption (compositional proof chaining)"]
        Sound["computationalSoundness (B.6 Probability Theorem)"]
    end

    subgraph L4["Layer 4: Cost Models & B.4 Constructivity (B.6 Cost Theorem)"]
        Res["ResourceAlgebra (Query, Rand, RAM, NAND, AT)"]
        Cost["Static & Dynamic Cost Bounds on ReductionBundle"]
        B4["B.4 Printer Lifting (s_B, c_B, c_A)-Constructive Security"]
    end

    subgraph L5["Layer 5: Tactics & Audit Tooling"]
        GH["game_hopping / by_abstraction / by_rand_abstraction / until_bad"]
        Ext["def_reduction (emits zero-axiom def + soundness theorem)"]
        Aud["#audit_constructive (CollectAxioms verification)"]
    end

    L1 --> L2
    L1 --> L3
    L2 --> L3
    L1 --> L4
    L3 --> L4
    L3 --> L5
    L4 --> L5
```

---

## 3. Layer 1: Computable Program & Reduction Syntax

Everything in Layer 1 is **strictly computable** (never marked `noncomputable`, lives in `Type 0` wherever possible, and contains no `PMF`, `ℝ`, or `Classical.choice`).

### 3.1 Oracle Specifications & Computable Randomness

We keep a lightweight, self-contained computable free monad (API-compatible with VCVio's `OracleSpec` / `OracleComp` / `simulateQ`, without forcing tight external commit pinning):

```lean
/-- An oracle interface mapping query inputs `I` to response types. -/
abbrev OracleSpec (I : Type) := I → Type

/-- Explicit finite discrete randomness (computable). -/
inductive RandOp : Type where
  | uniformFin (n : ℕ) (hn : 0 < n) : RandOp

def RandSpec : OracleSpec RandOp
  | .uniformFin n _ => Fin n

/-- Computable uniform sampling interface for finite types (avoids noncomputable `Fintype.equivFin`). -/
class ComputableSample (α : Type) where
  card     : ℕ
  card_pos : 0 < card
  decode   : Fin card → α
  bijective : Function.Bijective decode  -- Prop-only, erased at runtime
```

Standard computable instances cover `Bool`, `Fin (n + 1)`, `BitVec k`, `ZMod q` (`[NeZero q]`), products `α × β`, and concrete cyclic groups (via `i ↦ g ^ i.val` on `Fin (orderOf g)`).

### 3.2 Cost-Instrumented Computable Programs

To support Bernstein–Lange B.6 modularization, programs are parameterized by an **ambient primitive operation signature** `Op : OracleSpec OpI` (with a computable evaluator `evalOp : ∀ i, Op i`). Cryptographically meaningful operations (e.g., `enc.encrypt`, `prg.draw`, `groupMul`, `hash`, `cacheLookup`) are invoked via `.op`, while pure structural glue stays standard Lean code. Proofs that only care about query/randomness bounds can instantiate `OpI = Empty`.

```lean
/-- Computable free monad over an oracle interface. -/
inductive Comp {I : Type} (O : OracleSpec I) (α : Type) : Type where
  | pure (a : α) : Comp O α
  | call (q : I) (k : O q → Comp O α) : Comp O α

/-- Effects available to an adversary (or reduction initializer): oracle + randomness + typed ops. -/
inductive AdvI (OpI O_I : Type) : Type where
  | oracle (q : O_I)
  | rand   (r : RandOp)
  | op     (p : OpI)

def AdvSpec {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) :
    OracleSpec (AdvI OpI O_I)
  | .oracle q => O q
  | .rand r   => RandSpec r
  | .op p     => Op p

/-- Effects available to a stateful reduction query handler. -/
inductive RedI (OpI O_I S : Type) : Type where
  | oracle   (q : O_I)
  | rand     (r : RandOp)
  | op       (p : OpI)
  | getState
  | setState (s : S)

def RedSpec {OpI O_I : Type} (Op : OracleSpec OpI) (O : OracleSpec O_I) (S : Type) :
    OracleSpec (RedI OpI O_I S)
  | .oracle q   => O q
  | .rand r     => RandSpec r
  | .op p       => Op p
  | .getState   => S
  | .setState _ => Unit
```

Note that because `RandOp` does not quantify over `α : Type`, both `AdvSpec` and `RedSpec` stay in `Type 0`, avoiding universe bumps.

### 3.3 Computable Reductions (Oracle, Oriented, and Winning)

```lean
/-- Stateful randomized oracle transformer from `O₁` (inner/assumption) to `O₂` (outer/protocol). -/
structure OracleReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂) where
  stateType    : Type
  initialState : Comp (AdvSpec Op O₁) stateType
  queries      : (q : I₂) → Comp (RedSpec Op O₁ stateType) (O₂ q)

/-- An oriented indistinguishability reduction: applies `red` to adversary `D`, then XORs output with `flip`. -/
structure OrientedReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂) where
  red  : OracleReduction Op O₁ O₂
  flip : Bool := false

/-- A reduction targeting a WinGame `(O₁, Out₁)` from an adversary for `(O₂, Out₂)`:
    simulates `O₂` via `red`, then computes `Out₁` from the adversary's output and final reduction state. -/
structure WinReduction {OpI I₁ I₂ : Type}
    (Op : OracleSpec OpI) (O₁ : OracleSpec I₁) (O₂ : OracleSpec I₂)
    (Out₁ Out₂ : Type) where
  red      : OracleReduction Op O₁ O₂
  finalize : Out₂ → red.stateType → Comp (AdvSpec Op O₁) Out₁
```

**Applying a reduction to an adversary** (computable!):
- `OrientedReduction.applyToAdv (r : OrientedReduction Op O₁ O₂) (D : Comp (AdvSpec Op O₂) Bool) : Comp (AdvSpec Op O₁) Bool` runs `r.red.initialState`, simulates `D` with `r.red.queries` threading `r.red.stateType`, and returns `if r.flip then !b else b`.
- `WinReduction.applyToAdv (r : WinReduction Op O₁ O₂ Out₁ Out₂) (A : Comp (AdvSpec Op O₂) Out₂) : Comp (AdvSpec Op O₁) Out₁` runs `r.red.initialState`, simulates `A` to get `(out₂, st)`, and runs `r.finalize out₂ st`.

### 3.4 Eliminating `Classical.choice` from Hybrid Combiners (`RedFamily`)

In Hopscotch, `reduction_combiner_list` used `Classical.choice` to handle the unreachable branch when lifting `l[i]`'s state into `(i : Fin l.length) × l[i].stateType`, and flattened hybrid sequences into a runtime `List`. We fix **both**:

1. **Structured `RedFamily` tree (O(proof-depth) selection instead of $O(\ell)$ list flattening):**
   ```lean
   /-- Computable indexed family of oriented reductions targeting the same assumption `O₁`. -/
   inductive RedFamily {OpI : Type} (Op : OracleSpec OpI) :
       {I₁ I₂ : Type} → OracleSpec I₁ → OracleSpec I₂ → Type 1 where
     | empty  : RedFamily Op O₁ O₂
     | single (r : OrientedReduction Op O₁ O₂) : RedFamily Op O₁ O₂
     | append (f₁ f₂ : RedFamily Op O₁ O₂) : RedFamily Op O₁ O₂
     | family (n : ℕ) (f : Fin n → RedFamily Op O₁ O₂) : RedFamily Op O₁ O₂
     | familyUniform (n : ℕ) (w : ℕ) (f : Fin n → RedFamily Op O₁ O₂)
         (hw : ∀ i, (f i).weight = w) : RedFamily Op O₁ O₂   -- O(1) div/mod indexing for GGM / OTS!
     | flip   (f : RedFamily Op O₁ O₂) : RedFamily Op O₁ O₂
     | rcomp  {I₃ : Type} {O₃ : OracleSpec I₃}
         (outer : OracleReduction Op O₃ O₂) (inner : RedFamily Op O₁ O₃) : RedFamily Op O₁ O₂
   ```
   (An analogous `WinRedFamily` handles families of `WinReduction`s.)

2. **Computable `select` and fallback-free state lifting:**
   - `RedFamily.weight : RedFamily Op O₁ O₂ → ℕ` computes the total integer weight $w$.
   - `RedFamily.select (rf : RedFamily Op O₁ O₂) (idx : Fin rf.weight) : OrientedReduction Op O₁ O₂` selects the `idx`-th branch in $O(\text{depth})$ time (for `familyUniform`, via `idx / w` and `idx % w` in $O(1)$!).
   - `RedFamily.combine (rf : RedFamily Op O₁ O₂) (hw : 0 < rf.weight) : OrientedReduction Op O₁ O₂`:
     - State type: `Σ idx : Fin rf.weight, (rf.select idx).red.stateType`.
     - `initialState`: samples `idx ← uniformFin rf.weight hw`, initializes `st ← (rf.select idx).red.initialState`, returns `⟨idx, st⟩`.
     - `queries q`: reads `⟨idx, st⟩ ← getState`, then lifts `(rf.select idx).red.queries q` using **`st` itself** as the fallback value for the unreachable `idx' ≠ idx` branch — **zero `Classical.choice`, zero `Nonempty` assumption**.
     - Output orientation: returns `(rf.select idx).flip ^^ b` (by carrying `idx` through `applyToAdv` or packaging a single `AdvTransformer` returning `Bool`).

   *(Note: because `flip` can depend on the sampled `idx`, `CombinedIndReduction` tracks the sampled `idx`'s `flip` bit in its finalizer — i.e., a `CombinedIndReduction` is simply a `WinReduction` with `Out₁ = Bool, Out₂ = Bool` whose `finalize b ⟨idx, _⟩ := pure (if (rf.select idx).flip then !b else b)`! That unifies `OrientedReduction` and `WinReduction` into a single `AdvReduction` abstraction!)*

### 3.5 The Compiled Output Object (`ReductionBundle`)

For a protocol game $P$ and finite assumption suites `IndAs` (indexed by `IIdx`) and `WinAs` (indexed by `WIdx`):

```lean
/-- Explicit, computable collection of reductions extracted from a proof. -/
structure ReductionBundle {OpI : Type} (Op : OracleSpec OpI)
    (P : GameSpec) (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx) where
  indReds : (j : IIdx) → RedFamily Op (IndAs.spec j) P.spec
  winReds : (ℓ : WIdx) → WinRedFamily Op (WinAs.spec ℓ) P.spec (WinAs.out ℓ) P.out
  statLoss : ℕ → ℚ   -- or concrete non-negative real expression (kept computable in ℚ when possible!)
```

From any `bundle : ReductionBundle`, we immediately obtain:
1. **Per-assumption explicit computable attacks:** for every `j` with `0 < (bundle.indReds j).weight`, a concrete computable program `R_ind j : Adv P → Adv (IndAs j)`; for every `ℓ` with `0 < (bundle.winReds ℓ).weight`, a concrete computable program `R_win ℓ : Adv P → Adv (WinAs ℓ)`.
2. **Optional single disjoint-sum attack:** a derived computable reduction `bundle.toSumReduction : Adv P → Adv (⊕ⱼ IndAs j ⊕ ⊕ₗ WinAs ℓ)` that samples an assumption proportionally to its weight `w_j` / `u_ℓ` and invokes the corresponding reduction.

---

## 4. Layer 2: Denotational Semantics, Games & Equivalence

Layer 2 is allowed to be `noncomputable` (Mathlib `PMF`, `ENNReal`, `ℝ`) because it is used **only** for specifying games and proving `Prop` theorems—never inside reduction code.

### 4.1 Semantic Evaluation & `goodDoubleAction`

- `OracleImpl O` is identical to Hopscotch: `stateType : Type`, `initialState : PMF stateType`, `queries : QueryImpl O (RState stateType)`.
- Given a computable operation evaluator `evalOp : ∀ p, Op p`, `Comp.eval` interprets `RandOp.uniformFin n hn` as `PMF.uniformOfFintype (Fin n)`, `.op p` as `pure (evalOp p)`, and `.oracle q` via `impl.queries q`.
- **Dual action commutation (`goodDoubleAction`):** For every `r : OracleReduction Op O₁ O₂`, `o : OracleImpl O₁`, and adversary `A`:
  $$\text{run}(A, r \diamond o) = \text{run}(r.\text{applyToAdv}(A), o)$$
  *(for `WinReduction`, the joint distribution over `(out, finalState)` also commutes cleanly with `finalize`).*

### 4.2 Unified Security Games

```lean
/-- Two-oracle indistinguishability game. -/
structure IndGame {I : Type} (O : OracleSpec I) where
  left  : OracleImpl O
  right : OracleImpl O

/-- Single-oracle winning/search game (covers CR of fixed hash, factoring, EUF-CMA, etc.). -/
structure WinGame {I : Type} (O : OracleSpec I) (Out : Type) where
  impl : OracleImpl O
  win  : Out → impl.stateType → Prop
```

**Advantages:**
- Signed distinguishing advantage:
  $$\operatorname{adv}_{\pm}(D, G) := \Pr[\operatorname{run}(D, G.\text{left}) = \text{true}] - \Pr[\operatorname{run}(D, G.\text{right}) = \text{true}] \in [-1, 1]$$
- Unsigned distinguishing advantage: $\operatorname{adv}(D, G) := |\operatorname{adv}_{\pm}(D, G)| \in [0, 1]$.
- Winning probability:
  $$\operatorname{adv}_{\text{win}}(A, W) := \Pr_{(out, s) \leftarrow \operatorname{runWithState}(A, W.\text{impl})}[W.\text{win}\; out\; s] \in [0, 1]$$

### 4.3 Observational Equivalence, Statistical Closeness & Identical-Until-Bad

We generalize Hopscotch's `ObsEq` / `ObsEqBounded` along two orthogonal axes:

1. **Statistical Closeness (`ObsClose ro₁ ro₂ q_b δ`):**
   For every adversary $D$ making at most $q_b$ oracle queries (captured via adaptive transcript TV distance, or directly via `∀ D, queryDepth D ≤ q_b → |adv_±(D, ro₁, ro₂)| ≤ δ`):
   - `ObsEq ro₁ ro₂` is the special case `q_b = ⊤, δ = 0`.
   - `ObsEqBounded ro₁ ro₂ q_b` is the special case `δ = 0`.
   - All of Hopscotch's state-abstraction lemmas (`correctAbstraction`, `correctAbstractionBind`, `correctAbstractionBound`, `correctAbstractionBindBound`, `correctAbstractionB`, `mapStateBij`) immediately yield `ObsClose ro₁ ro₂ q_b 0`!
   - **Coupling / Per-Query Statistical Abstraction (`ObsCloseByCoupling`):** If a state coupling agrees except with probability $\le \epsilon_k$ on the $k$-th query (e.g., birthday collision $k / 2^n$), induction over $q$ queries yields `ObsClose ro₁ ro₂ q (∑_{k<q} ε_k)` (giving $q(q-1)/2^{n+1}$ for PRF/PRP switching and CBC-MAC).

2. **Identical-Until-Bad (`UntilBad ro₁ ro₂ q_b W r_ext`):**
   Captures the Fundamental Lemma of Game Playing (Bellare–Rogaway / Shoup) **constructively**:
   - Given two games `ro₁, ro₂ : OracleImpl O₂`, a target `WinGame O₁ Out₁`, and an **explicit computable extractor** `r_ext : WinReduction Op O₁ O₂ Out₁ Bool`:
   - If `ro₁` and `ro₂` admit a coupling whose output distributions agree whenever a bad event `Bad` does not occur, AND whenever `Bad` occurs in `ro₁` the extractor `r_ext` causes `W.win` to hold:
     $$\forall D,\; \operatorname{queryDepth}(D) \le q_b \implies |\operatorname{adv}_{\pm}(D, ro_1, ro_2)| \le \operatorname{adv}_{\text{win}}(r_{\text{ext}}.\text{applyToAdv}(D), W)$$
   - **Canonical example (B.7's $E_k \circ H$):** `ro₁` computes $f(H(m))$ with lazy random function $f$; `ro₂` computes $g(m)$ with lazy random function $g$. They are identical until the adversary queries $m_2 \neq m_1$ with $H(m_2) = H(m_1)$. The computable extractor `r_ext` maintains the table `(H(m) ↦ m)` and outputs `(m₁, m₂)` immediately upon collision—an explicit constructive reduction to fixed-function collision resistance of $H = \text{SHA-256}$!

---

## 5. Layer 3: Game-Hopping Proof Calculus & Soundness Theorem

### 5.1 Query-Aware Proof Trees (`IndProof` and `WinProof`)

To support compositional query-bounded reductions (fixing Hopscotch's `none`-only limitation on `reduction`), every `OracleReduction` carries a `QueryBound r q_outer q_inner : Prop` stating that for any adversary `A` with `queryDepth A ≤ q_outer`, `queryDepth (r.applyToAdv A) ≤ q_inner`.

```lean
inductive IndProof {OpI IIdx WIdx : Type} (Op : OracleSpec OpI)
    (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx) :
    (q_b : ENat) → {I : Type} → {O : OracleSpec I} → OracleImpl O → OracleImpl O → Type 1
  | assumption (j : IIdx) (q_b : ENat) :
      IndProof Op IndAs WinAs q_b (IndAs.game j).left (IndAs.game j).right
  | obsClose (q_b : ENat) (δ : ℝ) (hδ : 0 ≤ δ) :
      ObsClose ro₁ ro₂ q_b δ →
      IndProof Op IndAs WinAs q_b ro₁ ro₂
  | untilBad (ℓ : WIdx) (q_b : ENat)
      (r_ext : WinReduction Op (WinAs.spec ℓ) O (WinAs.out ℓ) Bool) :
      UntilBadSpec ro₁ ro₂ q_b (WinAs.game ℓ) r_ext →
      IndProof Op IndAs WinAs q_b ro₁ ro₂
  | reduction (r : OracleReduction Op O₁ O₂) (q_out q_in : ENat)
      (hq : QueryBound r q_out q_in) :
      IndProof Op IndAs WinAs q_in ro₁ ro₂ →
      IndProof Op IndAs WinAs q_out (r ◇ ro₁) (r ◇ ro₂)
  | symm (q_b : ENat) :
      IndProof Op IndAs WinAs q_b ro₁ ro₂ →
      IndProof Op IndAs WinAs q_b ro₂ ro₁
  | trans (rm : OracleImpl O) (q_b : ENat) :
      IndProof Op IndAs WinAs q_b ro₁ rm →
      IndProof Op IndAs WinAs q_b rm ro₂ →
      IndProof Op IndAs WinAs q_b ro₁ ro₂
  | longSequence (n : ℕ) (q_b : ENat) (ro : Fin (n + 1) → OracleImpl O) :
      ((i : Fin n) → IndProof Op IndAs WinAs q_b (ro i.castSucc) (ro i.succ)) →
      IndProof Op IndAs WinAs q_b (ro 0) (ro (Fin.last n))
```

**`WinProof` (for winning/search game goals $W_{\text{target}}$):**
A `WinProof` chains `WinGame`s using:
- `winAssumption (ℓ : WIdx)` (direct reduction to a `WinGame` assumption),
- `winReduction` (wrapping a `WinProof` with a computable `WinReduction`),
- `winHopInd` (hopping `W₁` to `W₂` via an `IndProof` when the winning predicate is computable: the distinguisher runs `A` and outputs `win_bool out st`!),
- `winHopStat δ` (statistical hop between winning games),
- `winIdeal δ` (terminal ideal game with $\forall A, \text{queryDepth}(A) \le q_b \implies \operatorname{adv}_{\text{win}}(A, W_{\text{ideal}}) \le \delta$).

### 5.2 Computable Compilation & Master Soundness Theorem (B.6 Probability Half)

`compile : IndProof Op IndAs WinAs q_b o₁ o₂ → ReductionBundle Op ...` recursively builds:
- `indReds j : RedFamily` (combining `symm` via `.flip`, `reduction r` via `.rcomp r`, `trans` via `.append`, `longSequence` via `.family` / `.familyUniform`),
- `winReds ℓ : WinRedFamily` (combining `untilBad` extractors across `trans`, `reduction`, `longSequence`),
- `statLoss : ℝ` (summing all `δ` terms across `trans` and `longSequence`).

**Theorem (`computationalSoundness_ind`):**
For every proof `π : IndProof Op IndAs WinAs q_b o₁ o₂` with `B := compile π`, and for **every** adversary `D : Comp (AdvSpec Op O) Bool` with `queryDepth D ≤ q_b`:

$$|\operatorname{adv}_{\pm}(D, o_1, o_2)| \;\le\; \sum_{j \in \operatorname{supp}(B.\text{ind})} w_j \cdot \big|\operatorname{adv}_{\pm}\big(R_j(D), A_j^0, A_j^1\big)\big| \;+\; \sum_{\ell \in \operatorname{supp}(B.\text{win})} u_\ell \cdot \operatorname{adv}_{\text{win}}\big(E_\ell(D), W_\ell\big) \;+\; \delta$$

where $w_j = (B.\text{indReds}\; j).\text{weight}$, $R_j = (B.\text{indReds}\; j).\text{combine}$, $u_\ell = (B.\text{winReds}\; \ell).\text{weight}$, and $E_\ell = (B.\text{winReds}\; \ell).\text{combine}$.

*(When there are no `untilBad` or `δ > 0` hops—i.e., the pure Hopscotch fragment—this strengthens to an **exact signed-advantage equality** $\operatorname{adv}_{\pm}(D, o_1, o_2) = \sum_j w_j \cdot \operatorname{adv}_{\pm}(R_j(D), A_j^0, A_j^1)$ with all positive weights $w_j$!)*

**Corollary (`constructive_disjunction` — "attack on $P \implies$ attack on either of $A_1 \dots A_n$"):**
Let $W_{\text{tot}} := \sum_j w_j + \sum_\ell u_\ell > 0$. For any adversary $D$ achieving $|\operatorname{adv}_{\pm}(D, o_1, o_2)| \ge \varepsilon > \delta$:
- Either $\exists j \in \operatorname{supp}(B.\text{ind})$ such that $|\operatorname{adv}_{\pm}(R_j(D), A_j^0, A_j^1)| \ge \frac{\varepsilon - \delta}{W_{\text{tot}}}$,
- Or $\exists \ell \in \operatorname{supp}(B.\text{win})$ such that $\operatorname{adv}_{\text{win}}(E_\ell(D), W_\ell) \ge \frac{\varepsilon - \delta}{W_{\text{tot}}}$.

Every candidate attack $R_j(D), E_\ell(D)$ is an **explicit computable program** already constructed in `B`.

### 5.3 Compositional Proof Chaining (`substAssumption`)

Given `π₁ : IndProof Op (A ⊕ B) W q₁ o₁ o₂` and a family of proofs `π₂ : (b : BIdx) → IndProof Op C W' (q₂ b) (B.left b) (B.right b)` where every reduction in `π₁` targeting `b` satisfies `QueryBound _ q₁ (q₂ b)`:
- `substAssumption π₁ π₂` yields a `IndProof Op (A ⊕ C) (W ⊕ W') q₁ o₁ o₂`.
- At the `ReductionBundle` level, weights compose as $w(c) = \sum_b w_1(b) \cdot w_2(b, c)$ and statistical losses compose as $\delta_{\text{tot}} = \delta_1 + \sum_b w_1(b) \cdot \delta_2(b)$, with composed reductions sampling pairs `(i, j)` uniformly via `RedFamily`.

---

## 6. Layer 4: Pluggable Cost Models & B.4 Constructivity (B.6 Cost Half)

Following Bernstein–Lange Appendix B.6, cost analysis is completely decoupled from the probability theorem above.

### 6.1 Generic `ResourceAlgebra` & `CostModel`

```lean
/-- Abstract resource algebra supporting sequential composition and worst-case branching. -/
class ResourceAlgebra (R : Type) where
  le   : R → R → Prop
  zero : R
  seq  : R → R → R     -- sequential composition
  join : R → R → R     -- max / sup over branches & inputs
  -- Monotonicity & associativity laws ...

structure CostModel (OpI O_I R : Type) [ResourceAlgebra R] where
  oracleCost : O_I → R
  randCost   : RandOp → R
  opCost     : OpI → R
  readCost   : R
  writeCost  : R
```

**Built-in instantiations:**
1. **Query Complexity:** `R = ℕ` (or per-oracle histogram `O_I → ℕ`), `seq = (+)`, `join = max`.
2. **Randomness Complexity:** `R = ℕ` (bits / `⌈log₂ n⌉` per `uniformFin n`), `seq = (+)`, `join = max`.
3. **Operation-Count / RAM (Time, Space):** `R = ℕ × ℕ`, `seq (t₁, s₁) (t₂, s₂) = (t₁ + t₂, max s₁ s₂)`, `join = componentwise max`.
4. **Bernstein–Lange AT (Area, Time):** `R = ℕ × ℕ` with scalar metric `AT(a, t) = a * t`, `seq (a₁, t₁) (a₂, t₂) = (a₁ + a₂, t₁ + t₂)` (or `(max a₁ a₂ + wireArea, t₁ + t₂)` for hardware reuse), `join = componentwise max`.

**Generic Cost Composition Theorem:**
For any `r : OracleReduction Op O₁ O₂` whose initialization has worst-case cost $\le c_{\text{init}}$ and whose per-query handler has worst-case cost $\le c_{\text{step}}$ (making at most $k$ inner queries per outer query), and any adversary `A` making at most $q$ queries with cost $c_A$:
$$\operatorname{cost}(r.\text{applyToAdv}(A)) \;\le\; c_{\text{init}} \;\mathbin{\text{seq}}\; c_A \;\mathbin{\text{seq}}\; (q \cdot c_{\text{step}})$$
For a `RedFamily` combiner `rf.combine`, its cost is bounded by the `join` (worst-case) over `idx : Fin rf.weight` plus one `uniformFin rf.weight` sample and $O(\text{depth}(rf))$ selection overhead!

### 6.2 Bernstein–Lange B.4 Constructivity (Printer Lifting)

In Appendix B.4, a $(s_B, c_B, c_A)$-constructive attack is a randomized **printer** $B$ (size $\le s_B$, cost $\le c_B$) whose output is an attack $A$ (cost $\le c_A$), evaluated by taking probability over the randomness of $B$, $A$, and the game.

In our framework, we model a printer distribution abstractly as a computable randomized generator `Printer (Adv P)` (or distribution $\mu_B$ over `Adv P` equipped with `(size_B, cost_B, advCostBound)`):
- Given an explicit reduction bundle `B_red` with component reductions $R_j, E_\ell$:
  - Define the derived constructive printer `liftPrinter R_j B := do let A ← B; pure (R_j A)`.
  - **Size & cost bound:** `size (liftPrinter R_j B) ≤ size B + size R_j + O(1)`, `cost (liftPrinter R_j B) ≤ cost B + O(size R_j)`, and every printed attack `R_j A` obeys the `CostModel` bound above.
  - **Constructive Advantage Lifting Theorem (B.4):** By linearity of expectation over $A \leftarrow \llbracket B \rrbracket$, the pointwise soundness theorem lifts **automatically** (with zero per-proof work!) to both B.4 advantage metrics:
    1. *Expected unsigned advantage:* $\mathbb{E}_{A \leftarrow B}[|\operatorname{adv}_{\pm}(A, P)|] \le \sum_j w_j \mathbb{E}_{A \leftarrow B}[|\operatorname{adv}_{\pm}(R_j(A), A_j)|] + \sum_\ell u_\ell \mathbb{E}_{A \leftarrow B}[\operatorname{adv}_{\text{win}}(E_\ell(A), W_\ell)] + \delta$.
    2. *Unsigned advantage of the randomized printed attack:* $|\mathbb{E}_{A \leftarrow B}[\operatorname{adv}_{\pm}(A, P)]| \le \sum_j w_j |\mathbb{E}_{A \leftarrow B}[\operatorname{adv}_{\pm}(R_j(A), A_j)]| + \sum_\ell u_\ell \mathbb{E}_{A \leftarrow B}[\operatorname{adv}_{\text{win}}(E_\ell(A), W_\ell)] + \delta$.

---

## 7. Layer 5: Tactics, Zero-Axiom Extraction & Audit Tooling

### 7.1 Avoiding Kernel Axiom Contamination (`def_reduction` + `#audit_constructive`)

A subtle Lean 4 pitfall: even if `compile : IndProof → ReductionBundle` is computable (because Lean erases `Prop` fields at runtime), `CollectAxioms` traverses kernel proof terms—so `#print axioms (compile myProof)` would report `Classical.choice` from erased `ObsEq` subproofs inside `myProof`!

We solve this cleanly via **B.6-style separation**:
1. The elaborator/command **`def_reduction myName ...`** (or manual B.6 style) defines:
   - `def myName_red : ReductionBundle ...` — a **pure, Prop-free computable definition** constructed purely from `OracleReduction` / `RedFamily` terms.
   - `theorem myName_sound : compile myProof = myName_red` (by `rfl` / `simp`), immediately yielding `theorem myName_advantage : AdvantageBound P As myName_red`.
2. **`#audit_constructive myName_red`** runs Lean's `Lean.collectAxioms` on `myName_red` and **fails with an error** if `Classical.choice` or `sorryAx` appears anywhere in its dependency closure. This mechanically certifies that the reduction program contains no hidden non-constructive choice.
3. **Executable smoke-testing:** A `StdGen` interpreter `Comp.runIO` lets users literally execute `myName_red` on concrete toy adversaries to verify behavior at runtime.

### 7.2 Tactic Parity with Hopscotch

We provide full parity with Hopscotch's ergonomic proof style, plus new tactics for statistical and until-bad hops:
- `game_hopping [G₀, G₁, ..., Gₙ]` / `game_hopping [...] using ...`
- `game_hopping_reduce_assumption` (matches both forward and `symm` assumptions automatically)
- `game_hopping_until_bad` (discharges `untilBad` steps using a provided computable extractor)
- `by_abstraction f`, `by_abstraction ← f`, `by_rand_abstraction f`, `by_rand_abstraction ← f`, `obs_eq_by_abstraction`
- `by_coupling` (for `ObsClose δ` statistical hops)
- Normalization simp sets & simprocs: `sRState`, `sStateT`, `sPMF`, `sReduction`, `game_hopping_unfold`, BitVec normalization (`GHSimpPMFBitVec`), finite-group normalization (`GH_group_norm`, `GH_group_random_exp`), and lazy-cache RF lemmas (`RF_caching`).

---

## 8. Repository Structure & Phased Implementation Roadmap

### Proposed Module Layout

```text
ConstructiveCrypto/
├── Comp/
│   ├── Comp.lean                 -- Computable free monad `Comp`, `OracleSpec`, `simulateQ`
│   ├── Rand.lean                 -- `RandOp`, `RandSpec`, `ComputableSample`, `StdGen` runner
│   ├── OracleImpl.lean           -- `RState`, `OracleImpl`, semantic `eval` to `PMF`
│   ├── Reduction.lean            -- `OracleReduction`, `OrientedReduction`, `WinReduction`, `◇`, `rcompose`
│   └── RedFamily.lean            -- Computable `RedFamily`, `WinRedFamily`, choice-free `combine`
├── Semantics/
│   ├── Game.lean                 -- `IndGame`, `WinGame`, `adv_±`, `adv_win`, `goodDoubleAction`
│   ├── ObsClose.lean             -- `ObsEq`, `ObsEqBounded`, `ObsClose δ`, state abstractions
│   └── UntilBad.lean             -- `UntilBadSpec` & Fundamental Lemma of Game Playing
├── Calculus/
│   ├── Assumptions.lean          -- `IndAssumptions`, `WinAssumptions`, `⊕` disjoint union
│   ├── ProofTree.lean            -- `IndProof`, `WinProof`, query-aware `reduction`, `longSequence`
│   ├── Compile.lean              -- Computable `compile → ReductionBundle` & `substAssumption`
│   └── Soundness.lean            -- `computationalSoundness_ind`, `computationalSoundness_win`, `constructive_disjunction`
├── Cost/
│   ├── ResourceAlgebra.lean      -- `ResourceAlgebra`, `CostModel`, Query/Rand/RAM/NAND/AT instances
│   ├── CostBounds.lean           -- Reduction & `RedFamily` cost composition theorems
│   └── ConstructivityB4.lean     -- B.4 `Printer` model & Constructive Advantage Lifting Theorem
├── Tactic/
│   ├── GameHopping.lean          -- `game_hopping`, `by_abstraction`, `by_rand_abstraction`, `until_bad`
│   ├── Audit.lean                -- `def_reduction`, `#audit_constructive`
│   └── Normalization/            -- `PMF`, `RState`, `BitVec`, `Group` simprocs
└── Examples/
    ├── Schemes/                  -- `PRG`, `PRF`, `SymEnc`, `PubEnc`, `MAC`, `Hash`
    ├── SecurityDefinitions/      -- `SecurePRG`, `SecurePRF`, `DDH`, `IndCpa`, `IndCca`, `EUFCMA`, `CollisionResistance`
    └── Proofs/                   -- Full Hopscotch parity suite + B.4/B.6/B.7 showcases
```

### Milestones & Case-Study Verification Matrix

| Milestone | Scope | Verification Targets |
|---|---|---|
| **M1: Computable Core & Semantics** | `Comp`, `Rand`, `OracleImpl`, `Reduction`, `RedFamily`, `goodDoubleAction`, `ObsEq` / `ObsClose` | Zero-`Classical.choice` `RedFamily.combine`; `#audit_constructive` passing on sample reductions |
| **M2: Calculus, Soundness & Tactics** | `IndProof`, `WinProof`, `UntilBad`, `compile`, `computationalSoundness`, `substAssumption`, `game_hopping` + `by_abstraction` tactics | Automated soundness & disjunction corollaries; `StdGen` `#eval` smoke tests |
| **M3: Core Hopscotch Parity Suite** | BitVec & Group simprocs, lazy-cache RF library | 1. Length-tripling PRG<br>2. Double SymEnc (`OTUC`)<br>3. `IND-CPA-Rand` $\implies$ `IND-CPA`<br>4. ElGamal `OTUC-Pub` from `DDH`<br>5. `OTUC-Pub` $\implies$ `OneTimeSecrecy` $\implies$ `IND-CPA-Pub` (**composed end-to-end from DDH!**)<br>6. `Encrypt-then-MAC` `IND-CCA` (both 2-oracle and native `WinGame` EUF-CMA) |
| **M4: Non-Constant Hybrids** | `familyUniform` $O(1)$ indexing + lazy batch-pair caching | 7. **GGM PRF from PRG** (non-constant depth $\kappa$, $O(1)$ hybrid index selection, `#audit_constructive` clean) |
| **M5: Cost Models & B.4/B.6/B.7 Showcases** | `ResourceAlgebra` (Query, Rand, RAM, AT), `CostBounds`, `ConstructivityB4` | 8. **$E_k \circ H$ MAC (B.7 flagship):** EUF-CMA from PRF ($E_k$) + fixed-hash CR ($H$) via `untilBad`<br>9. **PRF/PRP switching or birthday statistical hop (B.6):** explicit $\delta = q^2 / 2^{\ell+1}$ + AT/query cost theorem<br>10. **B.4 Printer Lifting** applied to ElGamal & $E_k \circ H$ |
