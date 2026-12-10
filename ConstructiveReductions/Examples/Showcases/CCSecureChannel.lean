import ConstructiveReductions.Calculus.Composition
import ConstructiveReductions.Cost.ResourceAlgebra
import ConstructiveReductions.Examples.Defs.PubEnc

/-!
# Showcase 7: Maurer Constructive Cryptography — DH Key Exchange + OTP → Secure Channel

Mechanizes the flagship **Maurer Constructive Cryptography (CC) / CryptHOL / SSProve**
composition theorem in pure Lean 4 with **zero Mathlib** and **zero `Classical.choice`**:

1. **Reusable Authentic Channel Resource (`authChannelComputable M`)**:
   - Honest Alice sends a single message `m : M` (`.inl m`),
   - Honest Bob authentically receives `Option M` (`.inr (.inl ())`),
   - Passive wiretapper Eve observes `Option M` (`.inr (.inr ())`).
2. **Component 1 — Diffie–Hellman Key Exchange (`dhKE_constructs`)**:
   - Protocol converter `dhKEProtocol G` constructs `idealKeyResource G` from `authKEChannel G`
     with executable simulator `dhKESimulator G`, reducing to `DecisionalDH G` (weight `1`, `δ = 0`).
3. **Parallel Framing (`Constructs.frameRight`)**:
   - Automatically lifts `dhKE_constructs` alongside an independent authentic payload channel
     `authChannelComputable G` (`AuthKE ‖ AuthMsg ──► Key ‖ AuthMsg`) with zero reproving!
4. **Component 2 — One-Time Pad Confidential Channel (`otpChannel_constructs`)**:
   - Protocol converter `otpProtocol G` (`c = m · k`, `dec = c · k⁻¹`) constructs `idealSecChannel G`
     (where Eve learns only `sent : Bool`, zero bits of `m`) from `Key ‖ AuthMsg` with executable
     simulator `otpSimulator G`, proved with exact information-theoretic `ObsEq` (`δ = 0`)!
5. **Algebraic Sequential Composition (`dhSecChannel_constructs`)**:
   - Combines Components 1 & 2 via `Constructs.frameRight` + `Constructs.composeSeq`, yielding:
     - Executable zero-`Classical.choice` composed protocol `dhSecChannelProtocol G`,
     - Executable zero-`Classical.choice` composed simulator `dhSecChannelSimulator G`,
     - Certified simulator peak memory bound (`dhSecChannelSimulator_peakStateLe`, `3` words!),
     - Standalone zero-`Classical.choice` DDH attack `dhSecChannel_ddh_red G`,
     - Master composed theorem `dhSecChannel_security` (`adv ≤ adv(R(D), DDH)`)!
-/

namespace ConstructiveReductions.Examples

section CCSecureChannel

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-! ## 1. Authentic Channel, Ideal Key, and Ideal Secure Channel Resources -/

/-- Query specification for a 1-message authentic channel over payload type `M`:
- `.inl m` (`aliceSend`): Alice sends `m : M` (first send accepted → `true`, subsequent → `false`),
- `.inr (.inl ())` (`bobRecv`): Bob receives `Option M` authentically,
- `.inr (.inr ())` (`eveRead`): Eve wiretaps `Option M`. -/
abbrev AuthChannelSpec (M : Type) : OracleSpec (M ⊕ (Unit ⊕ Unit)) :=
  fun
    | .inl _        => Bool
    | .inr (.inl _) => Option M
    | .inr (.inr _) => Option M

/-- Executable 1-message authentic channel resource over `M` (`ComputableOracleImpl`, zero choice). -/
def authChannelComputable (M : Type) : ComputableOracleImpl Op (AuthChannelSpec M) where
  stateType    := Option M
  initialState := Comp.pure none
  queries q st :=
    match q with
    | .inl m =>
      match st with
      | none   => Comp.pure (true, some m)
      | some _ => Comp.pure (false, st)
    | .inr (.inl ()) => Comp.pure (st, st)
    | .inr (.inr ()) => Comp.pure (st, st)

/-- Semantic 1-message authentic channel `OracleImpl`. -/
def authChannelOracle (M : Type) : OracleImpl (AuthChannelSpec M) where
  stateType    := Option M
  initialState := Dist.pure none
  queries q st :=
    match q with
    | .inl m =>
      match st with
      | none   => Dist.pure (true, some m)
      | some _ => Dist.pure (false, st)
    | .inr (.inl ()) => Dist.pure (st, st)
    | .inr (.inr ()) => Dist.pure (st, st)

/-- Exact definitional match between `(authChannelComputable M).toOracleImpl` and `authChannelOracle M`. -/
private theorem authChannelComputable_toOracleImpl (M : Type) :
    (authChannelComputable (Op := Op) M).toOracleImpl evalOp = authChannelOracle M := by
  unfold ComputableOracleImpl.toOracleImpl authChannelComputable authChannelOracle
  congr 1
  funext q st
  cases q with
  | inl m => cases st <;> rfl
  | inr r => cases r with
    | inl u => cases u; rfl
    | inr u => cases u; rfl

/-- Query specification for an ideal shared secret key over `G`:
- `.inl ()` (`honestGetKey`): Alice & Bob obtain the shared key `k : G`,
- `.inr ()` (`eveNull`): Eve gets `Unit` (zero information about `k`). -/
abbrev KeySpec (G : Type) : OracleSpec (Unit ⊕ Unit) :=
  pairSpec Unit G Unit Unit

/-- Ideal shared secret key resource over `G`: samples uniform `k ← G`, invisible to Eve. -/
def idealKeyResource (G : Type) [FiniteCyclicGroup G] : OracleImpl (KeySpec G) where
  stateType    := G
  initialState := ComputableSample.uniformDist G
  queries q k  :=
    match q with
    | .inl () => Dist.pure (k, k)
    | .inr () => Dist.pure ((), k)

/-- Constructed key interface exposing honest shared key `G` and Eve's DH wiretap `G × G`. -/
abbrev KeyWithEveSpec (G : Type) : OracleSpec (Unit ⊕ Unit) :=
  pairSpec Unit G Unit (G × G)

/-- Query specification for an ideal 1-message confidential authentic channel (`SecChannelSpec G`):
- `.inl m` (`aliceSend`): Alice sends `m : G` (first send → `true`),
- `.inr (.inl ())` (`bobRecv`): Bob receives `Option G` (exact `some m`),
- `.inr (.inr ())` (`eveLeak`): Eve learns ONLY `Bool` (`true` iff a message was sent, zero bits of `m`!). -/
abbrev SecChannelSpec (G : Type) : OracleSpec (G ⊕ (Unit ⊕ Unit)) :=
  fun
    | .inl _        => Bool
    | .inr (.inl _) => Option G
    | .inr (.inr _) => Bool

/-- Ideal 1-message confidential authentic channel resource (`Sec`). -/
def idealSecChannel (G : Type) : OracleImpl (SecChannelSpec G) where
  stateType    := Option G
  initialState := Dist.pure none
  queries q st :=
    match q with
    | .inl m =>
      match st with
      | none   => Dist.pure (true, some m)
      | some _ => Dist.pure (false, st)
    | .inr (.inl ()) => Dist.pure (st, st)
    | .inr (.inr ()) => Dist.pure (st.isSome, st)

/-- Constructed channel interface parameterized by Eve's auxiliary key-exchange leakage type `E`:
- `.inl m`: Alice sends `m : G` (`Bool`),
- `.inr (.inl ())`: Bob receives `Option G`,
- `.inr (.inr (.inl ()))`: Eve wiretaps the ciphertext `Option G`,
- `.inr (.inr (.inr ()))`: Eve wiretaps the KE transcript `E`. -/
abbrev FullSecChannelSpec (G E : Type) : OracleSpec (G ⊕ (Unit ⊕ (Unit ⊕ Unit))) :=
  fun
    | .inl _               => Bool
    | .inr (.inl _)        => Option G
    | .inr (.inr (.inl _)) => Option G
    | .inr (.inr (.inr _)) => E

/-! ## 2. Component 1: Diffie–Hellman Key Exchange (`AuthKE ──► Key`) -/

/-- Executable **Diffie–Hellman Key Exchange protocol converter** (`π_KE`):
samples `a, b ← Fin |G|`, sends `(g^a, g^b)` over `AuthKE`, derives shared key `k = g^(ab)`,
gives `k` to honest parties on `.inl ()`, and forwards Eve's wiretap on `.inr ()`. -/
def dhKEProtocol (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (AuthChannelSpec (G × G)) (KeyWithEveSpec G) where
  stateType    := G
  initialState :=
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun a =>
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun b =>
    (AdversaryComp.query (O := AuthChannelSpec (G × G))
      (.inl (grp.pow grp.gen a.val, grp.pow grp.gen b.val))).bind fun _ =>
    Comp.pure (grp.pow grp.gen (a.val * b.val))
  queries q :=
    match q with
    | .inl () => ReductionComp.get
    | .inr () =>
      (ReductionComp.query (O := AuthChannelSpec (G × G)) (.inr (.inr ()))).bind fun m =>
      Comp.pure (m.getD (grp.gen, grp.gen))

/-- Executable **Diffie–Hellman Key Exchange simulator** (`σ_KE`):
attaches to `idealKeyResource G`, samples independent dummy `(g^a', g^b')` for Eve, and passes
honest key requests `.inl ()` straight through to `idealKeyResource`. -/
def dhKESimulator (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (KeySpec G) (KeyWithEveSpec G) where
  stateType    := G × G
  initialState :=
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun a =>
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun b =>
    Comp.pure (grp.pow grp.gen a.val, grp.pow grp.gen b.val)
  queries q :=
    match q with
    | .inl () => ReductionComp.query (O := KeySpec G) (.inl ())
    | .inr () => ReductionComp.get

/-- Stateless zero-`Classical.choice` reduction embedding a `DDH` challenge `(g^a, g^b, g^z)` into
the `KeyWithEveSpec G` interface (serving `g^z` as the honest key and `(g^a, g^b)` to Eve). -/
def ddhToKERed (G : Type) :
    OracleReduction Op (DDHSpec G) (KeyWithEveSpec G) :=
  OracleReduction.stateless Op (DDHSpec G) (KeyWithEveSpec G) fun q =>
    match q with
    | .inl () => (ReductionComp.query (O := DDHSpec G) ()).bind fun t => Comp.pure t.2.2
    | .inr () => (ReductionComp.query (O := DDHSpec G) ()).bind fun t => Comp.pure (t.1, t.2.1)

#audit_constructive dhKEProtocol
#audit_constructive dhKESimulator
#audit_constructive ddhToKERed

/-- Hop 1A: `dhKEProtocol ◇ authChannelOracle (G × G) ≈ ddhToKERed ◇ ddhRealOracle G`. -/
private theorem dhKE_real_obsEq (G : Type) [grp : FiniteCyclicGroup G] :
    ObsEq ((dhKEProtocol (Op := Op) G).apply evalOp (authChannelOracle (G × G)))
          ((ddhToKERed (Op := Op) G).apply evalOp (ddhRealOracle G)) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction
    ((dhKEProtocol (Op := Op) G).apply evalOp (authChannelOracle (G × G)))
    ((ddhToKERed (Op := Op) G).apply evalOp (ddhRealOracle G))
    (fun st : G × Option (G × G) => ((), ((st.2.getD (grp.gen, grp.gen)).1, (st.2.getD (grp.gen, grp.gen)).2, st.1)))
    ⟨?_, ?_⟩ evalOp' D hD
  · simp only [OracleReduction.apply, dhKEProtocol, authChannelOracle, ddhToKERed,
      OracleReduction.stateless, ddhRealOracle, AdversaryComp.query, Comp.query, Comp.bind,
      OracleReduction.evalAdversaryState, RandSpec.toDist, Dist.pure_bind]
    rfl
  · intro q ⟨k, m⟩
    cases q with
    | inl u =>
      cases u
      simp only [OracleReduction.apply, dhKEProtocol, authChannelOracle, ddhToKERed,
        OracleReduction.stateless, ddhRealOracle, ReductionComp.get, ReductionComp.query,
        Comp.query, Comp.bind, OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]
    | inr u =>
      cases u
      simp only [OracleReduction.apply, dhKEProtocol, authChannelOracle, ddhToKERed,
        OracleReduction.stateless, ddhRealOracle, ReductionComp.query, Comp.query, Comp.bind,
        OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]

/-- Hop 1B: `ddhToKERed ◇ ddhIdealOracle G ≈ dhKESimulator ◇ idealKeyResource G`. -/
private theorem dhKE_ideal_obsEq (G : Type) [grp : FiniteCyclicGroup G] :
    ObsEq ((ddhToKERed (Op := Op) G).apply evalOp (ddhIdealOracle G))
          ((dhKESimulator (Op := Op) G).apply evalOp (idealKeyResource G)) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction
    ((ddhToKERed (Op := Op) G).apply evalOp (ddhIdealOracle G))
    ((dhKESimulator (Op := Op) G).apply evalOp (idealKeyResource G))
    (fun st : Unit × (G × G × G) => ((st.2.1, st.2.2.1), st.2.2.2))
    ⟨?_, ?_⟩ evalOp' D hD
  · simp only [OracleReduction.apply, ddhToKERed, OracleReduction.stateless, ddhIdealOracle,
      dhKESimulator, idealKeyResource, Comp.bind, OracleReduction.evalAdversaryState,
      RandSpec.toDist, Dist.map_bind, Dist.map_pure]
    have hunif : ComputableSample.uniformDist G =
        (Dist.uniformFin grp.order grp.order_pos).map (fun c => grp.pow grp.gen c.val) := rfl
    rw [hunif, Dist.bind_map]
    simp only [Dist.map, Dist.bind_assoc, Dist.pure_bind]
    have hinner : ∀ a : Fin grp.order,
        (Dist.uniformFin grp.order grp.order_pos).bind (fun b =>
          (Dist.uniformFin grp.order grp.order_pos).bind (fun c =>
            Dist.pure ((grp.pow grp.gen a.val, grp.pow grp.gen b.val), grp.pow grp.gen c.val))) =
        (Dist.uniformFin grp.order grp.order_pos).bind (fun c =>
          (Dist.uniformFin grp.order grp.order_pos).bind (fun b =>
            Dist.pure ((grp.pow grp.gen a.val, grp.pow grp.gen b.val), grp.pow grp.gen c.val))) :=
      fun _ => Dist.bind_comm _ _ _
    simp only [hinner]
    rw [Dist.bind_comm]
    rfl
  · intro q ⟨u, ga, gb, gz⟩
    cases u
    cases q with
    | inl u₀ =>
      cases u₀
      simp only [OracleReduction.apply, ddhToKERed, OracleReduction.stateless, ddhIdealOracle,
        dhKESimulator, idealKeyResource, ReductionComp.query, Comp.query, Comp.bind,
        OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]
    | inr u₀ =>
      cases u₀
      simp only [OracleReduction.apply, ddhToKERed, OracleReduction.stateless, ddhIdealOracle,
        dhKESimulator, idealKeyResource, ReductionComp.get, ReductionComp.query, Comp.query,
        Comp.bind, OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]

/-- **CC Component 1 (`dhKE_constructs`)**:
Diffie–Hellman Key Exchange constructs `idealKeyResource G` from `authChannelOracle (G × G)`
under `DecisionalDH G`, for unbounded `.top` queries! -/
def dhKE_constructs (G : Type) [FiniteCyclicGroup G] :
    Constructs (O_S := KeyWithEveSpec G) evalOp
      (IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G))
      WinAssumptions.empty .top
      (authChannelOracle (G × G)) (idealKeyResource G) where
  protocol  := dhKEProtocol G
  simulator := dhKESimulator G
  security  :=
    IndProof.trans ((ddhToKERed G).apply evalOp (ddhRealOracle G)) .top
      (IndProof.ofObsEq (dhKE_real_obsEq G))
    (IndProof.trans ((ddhToKERed G).apply evalOp (ddhIdealOracle G)) .top
      (IndProof.reduction (ddhToKERed G) .top .top (OracleReduction.QueryBound.toTop _ .top)
        (IndProof.assumption () .top))
      (IndProof.ofObsEq (dhKE_ideal_obsEq G)))

/-! ## 3. Component 2: One-Time Pad Confidential Channel (`Key ‖ AuthMsg ──► SecChannel`) -/

/-- Executable **One-Time Pad protocol converter** (`π_OTP`) over `Key ‖ AuthMsg`:
- Alice sends `m`: reads `k ← Key`, encrypts `c = m · k`, sends `c` over `AuthMsg`.
- Bob receives: reads `c? ← AuthMsg`, reads `k ← Key`, decrypts `c?.map (c · k⁻¹)`.
- Eve wiretaps ciphertext: forwards `AuthMsg`'s wiretap.
- Eve's KE leakage slot: forwards `Key`'s Eve interface (`Unit`). -/
def otpProtocol (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (SumSpec (KeySpec G) (AuthChannelSpec G)) (FullSecChannelSpec G Unit) :=
  OracleReduction.stateless Op _ _ fun q =>
    match q with
    | .inl m =>
      (ReductionComp.query (O := SumSpec (KeySpec G) (AuthChannelSpec G)) (.inl (.inl ()))).bind fun k =>
      ReductionComp.query (O := SumSpec (KeySpec G) (AuthChannelSpec G)) (.inr (.inl (grp.mul m k)))
    | .inr (.inl ()) =>
      (ReductionComp.query (O := SumSpec (KeySpec G) (AuthChannelSpec G)) (.inr (.inr (.inl ())))).bind fun c? =>
      (ReductionComp.query (O := SumSpec (KeySpec G) (AuthChannelSpec G)) (.inl (.inl ()))).bind fun k =>
      Comp.pure (c?.map fun c => grp.mul c (grp.inv k))
    | .inr (.inr (.inl ())) =>
      ReductionComp.query (O := SumSpec (KeySpec G) (AuthChannelSpec G)) (.inr (.inr (.inr ())))
    | .inr (.inr (.inr ())) =>
      ReductionComp.query (O := SumSpec (KeySpec G) (AuthChannelSpec G)) (.inl (.inr ()))

/-- Extended OTP protocol converter over `KeyWithEve ‖ AuthMsg` (passes Eve's DH transcript through!). -/
def otpProtocolExt (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (FullSecChannelSpec G (G × G)) :=
  OracleReduction.stateless Op _ _ fun q =>
    match q with
    | .inl m =>
      (ReductionComp.query (O := SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (.inl (.inl ()))).bind fun k =>
      ReductionComp.query (O := SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (.inr (.inl (grp.mul m k)))
    | .inr (.inl ()) =>
      (ReductionComp.query (O := SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (.inr (.inr (.inl ())))).bind fun c? =>
      (ReductionComp.query (O := SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (.inl (.inl ()))).bind fun k =>
      Comp.pure (c?.map fun c => grp.mul c (grp.inv k))
    | .inr (.inr (.inl ())) =>
      ReductionComp.query (O := SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (.inr (.inr (.inr ())))
    | .inr (.inr (.inr ())) =>
      ReductionComp.query (O := SumSpec (KeyWithEveSpec G) (AuthChannelSpec G)) (.inl (.inr ()))

/-- Executable **OTP simulator** (`σ_OTP`) attaching to `idealSecChannel G`:
caches a single uniform dummy group element `u ← G`; whenever Eve wiretaps the ciphertext,
queries `idealSecChannel`'s 1-bit leakage (`sent : Bool`) and returns `if sent then some u else none`! -/
def otpSimulator (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (SecChannelSpec G) (FullSecChannelSpec G Unit) where
  stateType    := G
  initialState :=
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun r =>
    Comp.pure (grp.pow grp.gen r.val)
  queries q :=
    match q with
    | .inl m => ReductionComp.query (O := SecChannelSpec G) (.inl m)
    | .inr (.inl ()) => ReductionComp.query (O := SecChannelSpec G) (.inr (.inl ()))
    | .inr (.inr (.inl ())) =>
      (ReductionComp.query (O := SecChannelSpec G) (.inr (.inr ()))).bind fun sent =>
      ReductionComp.get.bind fun u =>
      Comp.pure (if sent then some u else none)
    | .inr (.inr (.inr ())) => Comp.pure ()

/-- Lifted DH simulator (`σ_KE_lifted`): adds independent dummy DH transcript `(g^a', g^b')`
on Eve's KE interface while forwarding all Alice/Bob/ciphertext queries straight through! -/
def dhKESimulatorLifted (G : Type) [grp : FiniteCyclicGroup G] :
    OracleReduction Op (FullSecChannelSpec G Unit) (FullSecChannelSpec G (G × G)) where
  stateType    := G × G
  initialState :=
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun a =>
    (Comp.call (AdversaryEffect.rand (.uniformFin grp.order grp.order_pos)) Comp.pure).bind fun b =>
    Comp.pure (grp.pow grp.gen a.val, grp.pow grp.gen b.val)
  queries q :=
    match q with
    | .inl m => ReductionComp.query (O := FullSecChannelSpec G Unit) (.inl m)
    | .inr (.inl ()) => ReductionComp.query (O := FullSecChannelSpec G Unit) (.inr (.inl ()))
    | .inr (.inr (.inl ())) => ReductionComp.query (O := FullSecChannelSpec G Unit) (.inr (.inr (.inl ())))
    | .inr (.inr (.inr ())) => ReductionComp.get

#audit_constructive otpProtocol
#audit_constructive otpProtocolExt
#audit_constructive otpSimulator
#audit_constructive dhKESimulatorLifted

/-- Intermediate lazy-key OTP oracle: delays sampling the uniform OTP ciphertext `u ← G` until
Alice's first send, storing `(some (m, u))` so Bob recovers `m` and Eve sees `some u`! -/
private def otpLazyOracle (G : Type) [FiniteCyclicGroup G] :
    OracleImpl (FullSecChannelSpec G Unit) where
  stateType    := Option (G × G)
  initialState := Dist.pure none
  queries q st :=
    match q with
    | .inl m =>
      match st with
      | none   => (ComputableSample.uniformDist G).map fun u => (true, some (m, u))
      | some _ => Dist.pure (false, st)
    | .inr (.inl ())        => Dist.pure (st.map Prod.fst, st)
    | .inr (.inr (.inl ())) => Dist.pure (st.map Prod.snd, st)
    | .inr (.inr (.inr ())) => Dist.pure ((), st)

/-- Step 2A (Probabilistic abstraction via `uniformDist_mul_left`):
`otpLazyOracle G ≈ otpProtocol G ◇ (idealKeyResource G ‖ authChannelOracle G)`. -/
private theorem otpLazy_obsEq_real (G : Type) [grp : FiniteCyclicGroup G] :
    ObsEq (otpLazyOracle G)
          ((otpProtocol (Op := Op) G).apply evalOp (parOracle (idealKeyResource G) (authChannelOracle G))) := by
  let f : Option (G × G) → Dist (Unit × (G × Option G)) := fun
    | none        => (ComputableSample.uniformDist G).map fun k => ((), (k, none))
    | some (m, u) => Dist.pure ((), (grp.mul u (grp.inv m), some u))
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstractionBind (otpLazyOracle G)
    ((otpProtocol (Op := Op) G).apply evalOp (parOracle (idealKeyResource G) (authChannelOracle G)))
    f ⟨?_, ?_⟩ evalOp' D hD
  · simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
      parOracle, idealKeyResource, authChannelOracle, OracleReduction.evalAdversaryState,
      Dist.pure_bind, Dist.map_pure, f]
    simp only [Dist.map, Dist.bind_assoc, Dist.pure_bind]
  · intro q st
    cases q with
    | inl m =>
      cases st with
      | none =>
        simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
          parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query, Comp.bind,
          OracleReduction.evalReduction, Dist.pure_bind, Dist.bind_map, bindSecond, f]
        have hbij : (ComputableSample.uniformDist G).map (fun k => grp.mul m k) =
            ComputableSample.uniformDist G := FiniteCyclicGroup.uniformDist_mul_left m
        have hinv : ∀ k : G, grp.mul (grp.mul m k) (grp.inv m) = k := fun k => by
          rw [grp.mul_comm m k, grp.mul_assoc, grp.mul_comm m (grp.inv m), grp.inv_mul,
            grp.mul_comm k grp.one, grp.one_mul]
        calc
          (ComputableSample.uniformDist G).bind (fun u => Dist.pure (true, (), grp.mul u (grp.inv m), some u))
            = ((ComputableSample.uniformDist G).map (fun k => grp.mul m k)).bind
                (fun u => Dist.pure (true, (), grp.mul u (grp.inv m), some u)) := by rw [hbij]
          _ = (ComputableSample.uniformDist G).bind
                (fun k => Dist.pure (true, (), grp.mul (grp.mul m k) (grp.inv m), some (grp.mul m k))) := by
              rw [Dist.bind_map]
          _ = (ComputableSample.uniformDist G).bind (fun k => Dist.pure (true, (), k, some (grp.mul m k))) := by
              apply congrArg (Dist.bind (ComputableSample.uniformDist G))
              funext k; rw [hinv k]
      | some p =>
        rcases p with ⟨m₀, u⟩
        simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
          parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query, Comp.bind,
          OracleReduction.evalReduction, Dist.pure_bind, bindSecond, f]
        rfl
    | inr r =>
      cases r with
      | inl u₀ =>
        cases u₀
        cases st with
        | none =>
          simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
            parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query, Comp.bind,
            OracleReduction.evalReduction, Dist.pure_bind, Dist.bind_map, Option.map_none, bindSecond, f]
          rfl
        | some p =>
          rcases p with ⟨m₀, u⟩
          simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
            parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query, Comp.bind,
            OracleReduction.evalReduction, Dist.pure_bind, Option.map_some, bindSecond, f]
          have hdec : grp.mul u (grp.inv (grp.mul u (grp.inv m₀))) = m₀ := by
            have hinvProd : grp.inv (grp.mul u (grp.inv m₀)) = grp.mul (grp.inv u) m₀ := by
              have hl : grp.mul (grp.mul (grp.inv u) m₀) (grp.mul u (grp.inv m₀)) = grp.one := by
                calc
                  grp.mul (grp.mul (grp.inv u) m₀) (grp.mul u (grp.inv m₀))
                    = grp.mul (grp.mul (grp.inv u) u) (grp.mul m₀ (grp.inv m₀)) := by
                        rw [grp.mul_assoc, ← grp.mul_assoc m₀ u, grp.mul_comm m₀ u, grp.mul_assoc u m₀, ← grp.mul_assoc]
                  _ = grp.mul grp.one grp.one := by rw [grp.inv_mul, grp.mul_comm m₀, grp.inv_mul]
                  _ = grp.one := grp.one_mul grp.one
              have hr := congrArg (fun x => grp.mul x (grp.inv (grp.mul u (grp.inv m₀)))) hl
              rw [grp.mul_assoc, grp.mul_comm (grp.mul u (grp.inv m₀)), grp.inv_mul,
                grp.mul_comm _ grp.one, grp.one_mul, grp.one_mul] at hr
              exact hr.symm
            rw [hinvProd, ← grp.mul_assoc, grp.mul_comm u (grp.inv u), grp.inv_mul, grp.one_mul]
          simp only [Dist.map_pure, Dist.pure_bind, Option.map_some, hdec]
      | inr r₂ =>
        cases r₂ with
        | inl u₀ =>
          cases u₀
          cases st with
          | none =>
            simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
              parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query,
              OracleReduction.evalReduction, Dist.pure_bind, Dist.bind_map, Option.map_none, bindSecond, f]
            rfl
          | some p =>
            rcases p with ⟨m₀, u⟩
            simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
              parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query,
              OracleReduction.evalReduction, Dist.pure_bind, Option.map_some, bindSecond, f]
            rfl
        | inr u₀ =>
          cases u₀
          cases st with
          | none =>
            simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
              parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query,
              OracleReduction.evalReduction, Dist.pure_bind, Dist.bind_map, bindSecond, f]
            rfl
          | some p =>
            rcases p with ⟨m₀, u⟩
            simp only [otpLazyOracle, OracleReduction.apply, otpProtocol, OracleReduction.stateless,
              parOracle, idealKeyResource, authChannelOracle, ReductionComp.query, Comp.query,
              OracleReduction.evalReduction, Dist.pure_bind, bindSecond, f]
            rfl

/-- Step 2B (Probabilistic abstraction):
`otpLazyOracle G ≈ otpSimulator G ◇ idealSecChannel G`. -/
private theorem otpLazy_obsEq_sim (G : Type) [grp : FiniteCyclicGroup G] :
    ObsEq (otpLazyOracle G)
          ((otpSimulator (Op := Op) G).apply evalOp (idealSecChannel G)) := by
  let f : Option (G × G) → Dist (G × Option G) := fun
    | none        => (ComputableSample.uniformDist G).map fun u => (u, none)
    | some (m, u) => Dist.pure (u, some m)
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstractionBind (otpLazyOracle G)
    ((otpSimulator (Op := Op) G).apply evalOp (idealSecChannel G))
    f ⟨?_, ?_⟩ evalOp' D hD
  · simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel, Comp.bind,
      OracleReduction.evalAdversaryState, RandSpec.toDist, Dist.pure_bind, f]
    have hunif : ComputableSample.uniformDist G =
        (Dist.uniformFin grp.order grp.order_pos).map (fun r => grp.pow grp.gen r.val) := rfl
    rw [hunif, Dist.map_map]
    rfl
  · intro q st
    cases q with
    | inl m =>
      cases st with
      | none =>
        simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
          ReductionComp.query, Comp.query, OracleReduction.evalReduction, Dist.pure_bind,
          Dist.bind_map, bindSecond, f]
        rfl
      | some p =>
        rcases p with ⟨m₀, u⟩
        simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
          ReductionComp.query, Comp.query, OracleReduction.evalReduction, Dist.pure_bind,
          bindSecond, f]
        rfl
    | inr r =>
      cases r with
      | inl u₀ =>
        cases u₀
        cases st with
        | none =>
          simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
            ReductionComp.query, Comp.query, OracleReduction.evalReduction, Dist.pure_bind,
            Dist.bind_map, Option.map_none, bindSecond, f]
          rfl
        | some p =>
          rcases p with ⟨m₀, u⟩
          simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
            ReductionComp.query, Comp.query, OracleReduction.evalReduction, Dist.pure_bind,
            Option.map_some, bindSecond, f]
          rfl
      | inr r₂ =>
        cases r₂ with
        | inl u₀ =>
          cases u₀
          cases st with
          | none =>
            simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
              ReductionComp.query, ReductionComp.get, Comp.query, Comp.bind,
              OracleReduction.evalReduction, Dist.pure_bind, Dist.bind_map,
              Option.map_none, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bindSecond, f]
            rfl
          | some p =>
            rcases p with ⟨m₀, u⟩
            simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
              ReductionComp.query, ReductionComp.get, Comp.query, Comp.bind,
              OracleReduction.evalReduction, Dist.pure_bind,
              Option.map_some, Option.isSome_some, ↓reduceIte, bindSecond, f]
            rfl
        | inr u₀ =>
          cases u₀
          cases st with
          | none =>
            simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
              OracleReduction.evalReduction, Dist.pure_bind, Dist.bind_map, bindSecond, f]
            rfl
          | some p =>
            rcases p with ⟨m₀, u⟩
            simp only [otpLazyOracle, OracleReduction.apply, otpSimulator, idealSecChannel,
              OracleReduction.evalReduction, Dist.pure_bind, bindSecond, f]
            rfl

/-- **Information-Theoretic OTP Security (`otpChannel_obsEq`)**:
`otpProtocol ◇ (Key ‖ AuthMsg) ≈ otpSimulator ◇ Sec` (exact `ObsEq`, `δ = 0`, zero assumptions!). -/
theorem otpChannel_obsEq (G : Type) [FiniteCyclicGroup G] :
    ObsEq ((otpProtocol (Op := Op) G).apply evalOp (parOracle (idealKeyResource G) (authChannelOracle G)))
          ((otpSimulator (Op := Op) G).apply evalOp (idealSecChannel G)) := by
  intro OpI' Op' evalOp' D hD
  have h := ObsClose.trans (ObsClose.symm (otpLazy_obsEq_real (evalOp := evalOp) G))
    (otpLazy_obsEq_sim (evalOp := evalOp) G) evalOp' D hD
  simpa only [Rat.add_zero] using h

/-- **CC Component 2 (`otpChannel_constructs`)**:
One-Time Pad constructs `idealSecChannel G` from `idealKeyResource G ‖ authChannelOracle G`
with **zero computational assumptions** (`δ = 0`, parameterized over any assumption suite)! -/
def otpChannel_constructs (G : Type) [FiniteCyclicGroup G]
    {IIdx WIdx : Type} (IndAs : IndAssumptions IIdx) (WinAs : WinAssumptions WIdx) :
    Constructs (O_S := FullSecChannelSpec G Unit) evalOp IndAs WinAs .top
      (parOracle (idealKeyResource G) (authChannelOracle G))
      (idealSecChannel G) where
  protocol  := otpProtocol G
  simulator := otpSimulator G
  security  := IndProof.ofObsEq (otpChannel_obsEq G)

/-! ## 4. Algebraic Composition: DH Key Exchange + OTP → Secure Channel! -/

/-- **Converter Commutation (`dh_otp_commute_obsEq`)**:
honest `otpProtocolExt` commutes with Eve's framed DH simulator `(dhKESimulator ‖ id)` over `Key ‖ AuthMsg`! -/
private theorem dh_otp_commute_obsEq (G : Type) [grp : FiniteCyclicGroup G] :
    ObsEq
      ((otpProtocolExt (Op := Op) G).apply evalOp
        (((dhKESimulator (Op := Op) G).parLeft (AuthChannelSpec G)).apply evalOp
          (parOracle (idealKeyResource G) (authChannelOracle G))))
      ((dhKESimulatorLifted (Op := Op) G).apply evalOp
        ((otpProtocol (Op := Op) G).apply evalOp
          (parOracle (idealKeyResource G) (authChannelOracle G)))) := by
  intro OpI' Op' evalOp' D hD
  refine obsEq_of_correctAbstraction
    ((otpProtocolExt (Op := Op) G).apply evalOp
      (((dhKESimulator (Op := Op) G).parLeft (AuthChannelSpec G)).apply evalOp
        (parOracle (idealKeyResource G) (authChannelOracle G))))
    ((dhKESimulatorLifted (Op := Op) G).apply evalOp
      ((otpProtocol (Op := Op) G).apply evalOp
        (parOracle (idealKeyResource G) (authChannelOracle G))))
    (fun st : Unit × ((G × G) × (G × Option G)) => (st.2.1, ((), st.2.2)))
    ⟨?_, ?_⟩ evalOp' D hD
  · simp only [OracleReduction.apply, otpProtocolExt, otpProtocol, OracleReduction.stateless,
      OracleReduction.parLeft, dhKESimulator, dhKESimulatorLifted, parOracle, idealKeyResource,
      authChannelOracle, OracleReduction.evalAdversaryState, Dist.pure_bind, Dist.map_bind,
      Dist.map_pure, Dist.bind_assoc]
    apply congrArg (Dist.bind (ComputableSample.uniformDist G))
    funext k
    rfl
  · intro q ⟨u, dh, k, ct?⟩
    cases u
    cases q with
    | inl m =>
      cases ct? <;>
        simp only [OracleReduction.apply, otpProtocolExt, otpProtocol, OracleReduction.stateless,
          OracleReduction.parLeft, dhKESimulator, dhKESimulatorLifted, parOracle, idealKeyResource,
          authChannelOracle, OracleReduction.liftRedLeft, ReductionComp.query, Comp.query,
          Comp.bind, OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]
    | inr r =>
      cases r with
      | inl u₀ =>
        cases u₀
        simp only [OracleReduction.apply, otpProtocolExt, otpProtocol, OracleReduction.stateless,
          OracleReduction.parLeft, dhKESimulator, dhKESimulatorLifted, parOracle, idealKeyResource,
          authChannelOracle, OracleReduction.liftRedLeft, ReductionComp.query, Comp.query,
          Comp.bind, OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]
      | inr r₂ =>
        cases r₂ with
        | inl u₀ =>
          cases u₀
          simp only [OracleReduction.apply, otpProtocolExt, otpProtocol, OracleReduction.stateless,
            OracleReduction.parLeft, dhKESimulator, dhKESimulatorLifted, parOracle, idealKeyResource,
            authChannelOracle, ReductionComp.query, Comp.query, OracleReduction.evalReduction,
            Dist.pure_bind, Dist.map_pure, mapSecond]
        | inr u₀ =>
          cases u₀
          simp only [OracleReduction.apply, otpProtocolExt, otpProtocol, OracleReduction.stateless,
            OracleReduction.parLeft, dhKESimulator, dhKESimulatorLifted, parOracle, idealKeyResource,
            authChannelOracle, OracleReduction.liftRedLeft, ReductionComp.get, ReductionComp.query,
            Comp.query, OracleReduction.evalReduction, Dist.pure_bind, Dist.map_pure, mapSecond]

/-- **Flagship Maurer Constructive Cryptography Composition (`dhSecChannel_constructs`)**:
composes `dhKE_constructs` + `Constructs.frameRight` + `otpChannel_constructs` via
`Constructs.composeSeq`, automatically constructing `idealSecChannel G` from
`authChannelOracle (G × G) ‖ (authChannelComputable G).toOracleImpl` under `DecisionalDH G`! -/
def dhSecChannel_constructs (G : Type) [FiniteCyclicGroup G] :
    Constructs (O_S := FullSecChannelSpec G (G × G)) evalOp
      (IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G))
      WinAssumptions.empty .top
      (parOracle (authChannelOracle (G × G)) ((authChannelComputable (Op := Op) G).toOracleImpl evalOp))
      (idealSecChannel G) :=
  let c1Framed := (dhKE_constructs (evalOp := evalOp) G).frameRight (authChannelComputable G)
  let c2 : Constructs (O_S := FullSecChannelSpec G Unit) evalOp
      (IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G)) WinAssumptions.empty .top
      (parOracle (idealKeyResource G) ((authChannelComputable (Op := Op) G).toOracleImpl evalOp))
      (idealSecChannel G) :=
    { protocol  := otpProtocol G
      simulator := otpSimulator G
      security  := IndProof.ofObsEq (by
        rw [authChannelComputable_toOracleImpl]
        exact otpChannel_obsEq (evalOp := evalOp) G) }
  Constructs.composeSeq c1Framed c2 (otpProtocolExt G) (dhKESimulatorLifted G)
    (OracleReduction.QueryBound.toTop _ .top)
    (OracleReduction.QueryBound.toTop _ .top)
    (by
      dsimp only [c1Framed, c2, Constructs.frameRight, dhKE_constructs]
      rw [authChannelComputable_toOracleImpl]
      exact dh_otp_commute_obsEq (evalOp := evalOp) G)

/-! ## 5. Standalone Audited Protocol, Simulator (with Memory Bound), & DDH Attack -/

/-- Standalone **zero-`Classical.choice`** composed DH-OTP protocol converter
`((dhKEProtocol G ‖ id) ∘ otpProtocolExt G)`. -/
def dhSecChannelProtocol (G : Type) [FiniteCyclicGroup G] :
    OracleReduction Op (SumSpec (AuthChannelSpec (G × G)) (AuthChannelSpec G))
      (FullSecChannelSpec G (G × G)) :=
  ((dhKEProtocol G).parLeft (AuthChannelSpec G)).compose (otpProtocolExt G)

/-- Standalone **zero-`Classical.choice`** composed DH-OTP simulator
`(otpSimulator G ∘ dhKESimulatorLifted G)`. -/
def dhSecChannelSimulator (G : Type) [FiniteCyclicGroup G] :
    OracleReduction Op (SecChannelSpec G) (FullSecChannelSpec G (G × G)) :=
  (otpSimulator G).compose (dhKESimulatorLifted G)

/-- Standalone **zero-`Classical.choice`** DDH attack extracted from the composed CC proof:
`(ddhToKERed G ∘ (frameRight AuthMsg) ∘ otpProtocolExt G)`. -/
def dhSecChannel_ddh_red (G : Type) [FiniteCyclicGroup G] :
    WinReduction Op (DDHSpec G) (FullSecChannelSpec G (G × G)) Bool Bool :=
  WinReduction.ofOriented
    { red := ((ddhToKERed G).compose (OracleReduction.frameRight (KeyWithEveSpec G) (authChannelComputable G))).compose
               (otpProtocolExt G)
    , flip := false }

#audit_constructive dhSecChannelProtocol
#audit_constructive dhSecChannelSimulator
#audit_constructive dhSecChannel_ddh_red

/-- **Certified Simulator Peak Memory (`dhSecChannelSimulator_peakStateLe`)**:
certifies that the composed CC simulator `dhSecChannelSimulator G` occupies at most **`3` words**
(`(G × G) × G` for simulated `(g^a', g^b')` and dummy ciphertext `u`) across arbitrary unbounded
adversary queries! (Neither CryptHOL nor SSProve can certify executable simulator memory bounds.) -/
def dhSecChannelSimulator_peakStateLe (G : Type) [FiniteCyclicGroup G] :
    (dhSecChannelSimulator (Op := Op) G).PeakStateLe (fun _ => 3) 3 where
  Inv _         := True
  inv_mem _ _   := Nat.le_refl 3
  init_inv      := by
    have hall : ∀ {α : Type} (c : AdversaryComp Op (SecChannelSpec G) α),
        AdversaryOutputPred (fun _ => True) c := fun c => by
      induction c with
      | pure _ => exact .pure trivial
      | call i k ih => exact .call i k ih
    exact hall _
  step_safe q s _ := by
    have hall : ∀ {S α : Type} (c : ReductionComp Op (SecChannelSpec G) S α)
        (st : S), ReductionStateSafe (fun _ => 3) (fun _ => True) 3 c st := by
      intro S α c st
      induction c generalizing st with
      | pure a => exact .pure a trivial
      | call i k ih =>
        cases i with
        | oracle q' => exact .oracle q' _ (fun r => ih r st)
        | rand rd   => exact .rand rd _ (fun x => ih x st)
        | op p      => exact .op p _ (fun y => ih y st)
        | getState  => exact .getState _ (ih st st)
        | setState s' => exact .setState s' _ (Nat.le_refl 3) (ih () s')
    exact hall ((dhSecChannelSimulator G).queries q) s

/-- **Master Composed CC Security Theorem (`dhSecChannel_security`)**:
for EVERY `FiniteCyclicGroup G` and EVERY (unbounded!) distinguisher `D`:
`adv(D, dhSecChannelProtocol ◇ (AuthKE ‖ AuthMsg), dhSecChannelSimulator ◇ Sec) ≤ adv(dhSecChannel_ddh_red(D), DDH)`! -/
theorem dhSecChannel_security (G : Type) [FiniteCyclicGroup G]
    (D : AdversaryComp Op (FullSecChannelSpec G (G × G)) Bool) :
    unsignedAdvantage evalOp D
      ((dhSecChannelProtocol G).apply evalOp (parOracle (authChannelOracle (G × G)) (authChannelOracle G)))
      ((dhSecChannelSimulator G).apply evalOp (idealSecChannel G)) ≤
    unsignedAdvantage evalOp ((dhSecChannel_ddh_red (Op := Op) G).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) := by
  have hsound := computationalSoundness_ind (dhSecChannel_constructs (evalOp := evalOp) G).security
    D (Comp.QueryLe.top _ _)
  have hwin : (compileInd (dhSecChannel_constructs (evalOp := evalOp) G).security).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hstat : (compileInd (dhSecChannel_constructs (evalOp := evalOp) G).security).statLoss = 0 := by
    dsimp only [dhSecChannel_constructs, Constructs.composeSeq, Constructs.frameRight,
      dhKE_constructs, otpChannel_constructs, compileInd, IndProof.ofObsEq, IndProof.frameRight,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    grind
  have hred : (compileInd (dhSecChannel_constructs (evalOp := evalOp) G).security).indUnsignedSum evalOp D =
      unsignedAdvantage evalOp ((dhSecChannel_ddh_red (Op := Op) G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
    dsimp only [IndReductionBundle.indUnsignedSum, IndAssumptions.single,
      dhSecChannel_constructs, Constructs.composeSeq, Constructs.frameRight,
      dhKE_constructs, otpChannel_constructs, compileInd, IndProof.ofObsEq, IndProof.frameRight,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single,
      OrientedReduction.identity, signedAdvantage_oriented_false,
      signedAdvantage_identity_applyToAdversary]
    have h0l : ∀ x : Rat, 0 + x = x := fun x => by grind
    have h0r : ∀ x : Rat, x + 0 = x := fun x => by grind
    simp only [h0l, h0r]
    dsimp only [dhSecChannel_ddh_red, WinReduction.ofOriented, WinReduction.applyToAdversary,
      OracleReduction.applyToAdversary_compose]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hfin : ((OracleReduction.compose (OracleReduction.compose (ddhToKERed (Op := Op) G)
          (OracleReduction.frameRight (KeyWithEveSpec G) (authChannelComputable G)))
          (otpProtocolExt G)).applyToAdversaryWithState D).bind (fun p => Comp.pure p.1) =
        (ddhToKERed (Op := Op) G).applyToAdversary
          ((OracleReduction.frameRight (KeyWithEveSpec G) (authChannelComputable G)).applyToAdversary
            ((otpProtocolExt G).applyToAdversary D)) := by
      have hmap : ((OracleReduction.compose (OracleReduction.compose (ddhToKERed (Op := Op) G)
            (OracleReduction.frameRight (KeyWithEveSpec G) (authChannelComputable G)))
            (otpProtocolExt G)).applyToAdversaryWithState D).bind (fun p => Comp.pure p.1) =
          (OracleReduction.compose (OracleReduction.compose (ddhToKERed (Op := Op) G)
            (OracleReduction.frameRight (KeyWithEveSpec G) (authChannelComputable G)))
            (otpProtocolExt G)).applyToAdversary D := rfl
      rw [hmap, OracleReduction.applyToAdversary_compose, OracleReduction.applyToAdversary_compose]
    rw [hfin]
    rfl
  rw [hred, hwin, hstat, Rat.add_zero, Rat.add_zero] at hsound
  change unsignedAdvantage evalOp D
      ((dhSecChannelProtocol G).apply evalOp
        (parOracle (authChannelOracle (G × G)) ((authChannelComputable (Op := Op) G).toOracleImpl evalOp)))
      ((dhSecChannelSimulator G).apply evalOp (idealSecChannel G)) ≤ _ at hsound
  rw [authChannelComputable_toOracleImpl] at hsound
  exact hsound

end CCSecureChannel

end ConstructiveReductions.Examples
