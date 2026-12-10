import ConstructiveReductions.Examples.Defs.PubEnc

/-!
# Showcase 5: Tight Weight-2 Random-Self-Reducibility ElGamal `IND-CPA-Pub` from `DDH`

Constructive proof of **Bellare–Boldyreva–Micali (2000)** random-self-reducibility for
multi-message ElGamal `IND-CPA-Pub` over any prime-order cyclic group `PrimeOrderCyclicGroup G`:

- **Existing Hybrid Proof (`ddh_elGamal_indCpaPub_proof`)**:
  - Weight `2 * q` (grows linearly with queries `q`), statistical loss `δ = 0`,
    per-query cost `1 pow + 1 mul` (only 1 challenge query re-uses DDH; other queries encrypt normally).
- **This Tight Random-Self-Reducibility Proof (`ddh_elGamal_tight_indCpaPub_proof`)**:
  - Constant weight **`2`** (completely independent of `q`, valid even for unbounded `.top` queries!),
  - Statistical loss **`δ = 1 / |G|`** (the probability that a random DDH triple `(g^a, g^b, g^c)`
    accidentally satisfies `c ≡ a * b (mod |G|)`),
  - Higher per-query algebraic cost: **`4 pow + 3 mul`** per encryption query (re-randomizing the
    single DDH challenge `(g^a, g^b, g^z)` into `(g^b)^u · g^v` and `m · (g^z)^u · (g^a)^v`).

Together with `ddh_elGamal_indCpaPub_proof`, this creates a genuine **Pareto frontier** on our
Verified Constructive Proof Leaderboard (`ConstructiveReductions.Leaderboard`)!
-/

namespace ConstructiveReductions.Examples

section ElGamalTightIndCpaPub

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-! ## 1. Explicit Zero-`Classical.choice` Random-Self-Reducibility Reduction -/

/-- Random-self-reducibility oracle reduction `ddhTightRerandRed G b` from multi-message
ElGamal `IND-CPA-Pub` to `DecisionalDH G`:
- Setup: queries the DDH oracle once to obtain `(g^a, g^b, g^z)`.
- `.inl ()` (`getPK`): returns `g^a`.
- `.inr (m₀, m₁)` (`lor`): samples fresh `u, v ← Fin grp.order`, picks `m := if b then m₁ else m₀`,
  and returns `((g^b)^u · g^v, m · (g^z)^u · (g^a)^v)`. -/
def ddhTightRerandRed (G : Type) [grp : FiniteCyclicGroup G] (b : Bool) :
    OracleReduction Op (DDHSpec G) (PubLoRSpec G G (G × G)) where
  stateType := G × G × G
  initialState := AdversaryComp.query ()
  queries q :=
    match q with
    | .inl () =>
      ReductionComp.get.bind fun st =>
      Comp.pure st.1
    | .inr p =>
      ReductionComp.get.bind fun st =>
      (ReductionComp.sample (Fin grp.order)).bind fun u =>
      (ReductionComp.sample (Fin grp.order)).bind fun v =>
        let m := if b then p.2 else p.1
        let c₁ := grp.mul (grp.pow st.2.1 u.val) (grp.pow grp.gen v.val)
        let c₂ := grp.mul m (grp.mul (grp.pow st.2.2 u.val) (grp.pow st.1 v.val))
        Comp.pure (c₁, c₂)

/-- Reduction family of constant weight `2`: combines `ddhTightRerandRed G false` (unflipped)
and `ddhTightRerandRed G true` (flipped). -/
def ddh_elGamal_tight_indCpaPub_family (G : Type) [FiniteCyclicGroup G] :
    ReductionFamily Op (DDHSpec G) (PubLoRSpec G G (G × G)) :=
  ReductionFamily.append
    (ReductionFamily.single (Op := Op) { red := ddhTightRerandRed G false, flip := false })
    (ReductionFamily.single (Op := Op) { red := ddhTightRerandRed G true,  flip := true  })

/-- Standalone **zero-`Classical.choice`** constant-weight-`2` DDH distinguisher extracted from
the tight random-self-reducibility ElGamal `IND-CPA-Pub` proof! -/
def ddh_elGamal_tight_indCpaPub_red (G : Type) [FiniteCyclicGroup G] :
    WinReduction Op (DDHSpec G) (PubLoRSpec G G (G × G)) Bool Bool :=
  (ddh_elGamal_tight_indCpaPub_family G).combine (Nat.zero_lt_succ 1)

#audit_constructive ddh_elGamal_tight_indCpaPub_red

/-! ## 2. Modular Arithmetic Bijection Lemmas (Zero Mathlib) -/

private theorem mod_sub_add_cancel {p x y : Nat} (hp : 0 < p) (hx : x < p) :
    (x + p - y % p + y) % p = x := by
  have hlt : y % p < p := Nat.mod_lt y hp
  rw [Nat.add_mod, Nat.mod_add_mod]
  have h3 : x + p - y % p + y % p = x + p := by omega
  rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private theorem mod_sub_of_add_mod {p a b s : Nat} (hp : 0 < p) (hb : b < p)
    (h : (a % p + b) % p = s) :
    (s + p - a % p) % p = b := by
  have ha : a % p < p := Nat.mod_lt a hp
  by_cases hlt : a % p + b < p
  · have h1 : a % p + b = s := by rw [← Nat.mod_eq_of_lt hlt]; exact h
    have h2 : s + p - a % p = b + p := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hb]
  · have h1 : a % p + b - p = s := by
      have hm : (a % p + b) % p = a % p + b - p := by
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      rw [← hm]; exact h
    have h2 : s + p - a % p = b := by omega
    rw [h2, Nat.mod_eq_of_lt hb]

/-- Shifting a uniform scalar `v : Fin p` by any constant `k : Nat` modulo `p` preserves
`Dist.uniformFin p hp`. -/
private theorem uniformFin_map_add (p : Nat) (hp : 0 < p) (k : Nat) :
    (Dist.uniformFin p hp).map (fun v : Fin p => (⟨(k + v.val) % p, Nat.mod_lt _ hp⟩ : Fin p)) =
    Dist.uniformFin p hp := by
  apply Dist.uniformFin_map_bijective hp
  · intro x y hxy
    have hval : (k + x.val) % p = (k + y.val) % p := congrArg Fin.val hxy
    have hx : (k % p + x.val) % p = (k + y.val) % p := by
      rw [Nat.mod_add_mod]; exact hval
    have hy : (k % p + y.val) % p = (k + y.val) % p := Nat.mod_add_mod k p y.val
    have h1 := mod_sub_of_add_mod hp x.isLt hx
    have h2 := mod_sub_of_add_mod hp y.isLt hy
    exact Fin.ext (h1.symm.trans h2)
  · intro y
    refine ⟨⟨(y.val + p - k % p) % p, Nat.mod_lt _ hp⟩, ?_⟩
    apply Fin.ext
    dsimp only
    rw [Nat.add_mod_mod]
    have hcomm : k + (y.val + p - k % p) = (y.val + p - k % p) + k := Nat.add_comm _ _
    rw [hcomm]
    exact mod_sub_add_cancel hp y.isLt

/-- Core 2×2 invertible linear map modulo prime `p`: when `c ≠ (a * b) % p`,
`(u, v) ↦ ((b * u + v) % p, (c * u + a * v) % p)` is a bijection on `Fin p × Fin p`! -/
private theorem linear_rerand_bijective {p : Nat} (hp : 0 < p)
    (hinv_mod : ∀ d : Nat, 0 < d → d < p → ∃ inv : Nat, (d * inv) % p = 1)
    (a b c : Fin p) (hne : c.val ≠ (a.val * b.val) % p) :
    let φ : Fin p × Fin p → Fin p × Fin p := fun uv =>
      (⟨(b.val * uv.1.val + uv.2.val) % p, Nat.mod_lt _ hp⟩,
       ⟨(c.val * uv.1.val + a.val * uv.2.val) % p, Nat.mod_lt _ hp⟩)
    (∀ x y, φ x = φ y → x = y) ∧ (∀ y, ∃ x, φ x = y) := by
  intro φ
  let abm := (a.val * b.val) % p
  have habmLt : abm < p := Nat.mod_lt _ hp
  let d := (c.val + p - abm) % p
  have hdLt : d < p := Nat.mod_lt _ hp
  have hdPos : 0 < d := by
    have hcLt := c.isLt
    have h1 : 0 < c.val + p - abm := by omega
    have h2 : c.val + p - abm < 2 * p := by omega
    by_cases hcmp : c.val + p - abm < p
    · have : d = c.val + p - abm := Nat.mod_eq_of_lt hcmp
      omega
    · have : d = c.val + p - abm - p := by
        dsimp only [d]
        rw [Nat.mod_eq_sub_mod (by omega)]
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have habd : (a.val * b.val + d) % p = c.val := by
    dsimp only [d, abm]
    rw [Nat.add_mod_mod]
    have hcomm : a.val * b.val + (c.val + p - (a.val * b.val) % p) =
        (c.val + p - (a.val * b.val) % p) + a.val * b.val := Nat.add_comm _ _
    rw [hcomm]
    exact mod_sub_add_cancel hp c.isLt
  rcases hinv_mod d hdPos hdLt with ⟨inv, hinv⟩
  -- Explicit two-sided inverse `ψ`!
  let ψ : Fin p × Fin p → Fin p × Fin p := fun rs =>
    let u := ((rs.2.val + p - (a.val * rs.1.val) % p) * inv) % p
    let v := (rs.1.val + p - (b.val * u) % p) % p
    (⟨u, Nat.mod_lt _ hp⟩, ⟨v, Nat.mod_lt _ hp⟩)
  -- Helper: `(s' + p - (a * r') % p) % p = (d * u) % p` when `(r', s') = φ (u, v)`.
  have hleft : ∀ uv : Fin p × Fin p, ψ (φ uv) = uv := by
    intro ⟨u, v⟩
    let r' := (b.val * u.val + v.val) % p
    let s' := (c.val * u.val + a.val * v.val) % p
    have hs'_eq : (a.val * r' + d * u.val) % p = s' := by
      dsimp only [r', s']
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.mul_mod, ← Nat.add_mod]
      have halg : a.val * (b.val * u.val + v.val) + d * u.val = (a.val * b.val + d) * u.val + a.val * v.val := by
        grind
      rw [halg]
      have hcu : ((a.val * b.val + d) * u.val) % p = (c.val * u.val) % p := by
        rw [Nat.mul_mod, habd, Nat.mul_mod c.val, Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt u.isLt,
          Nat.mod_eq_of_lt u.isLt]
      rw [Nat.add_mod, hcu, ← Nat.add_mod]
    have hdiff : (s' + p - (a.val * r') % p) % p = (d * u.val) % p := by
      have hsum : ((a.val * r') % p + (d * u.val) % p) % p = s' := by
        rw [Nat.mod_add_mod, Nat.add_mod_mod]; exact hs'_eq
      exact mod_sub_of_add_mod hp (Nat.mod_lt _ hp) hsum
    have hu_eq : ((s' + p - (a.val * r') % p) * inv) % p = u.val := by
      rw [Nat.mul_mod, hdiff, ← Nat.mul_mod]
      have hmul : d * u.val * inv = d * inv * u.val := by grind
      rw [hmul, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p),
        Nat.mod_eq_of_lt u.isLt]
    have hv_eq : (r' + p - (b.val * u.val) % p) % p = v.val := by
      have hsum : ((b.val * u.val) % p + v.val) % p = r' := by
        dsimp only [r']; exact Nat.mod_add_mod (b.val * u.val) p v.val
      exact mod_sub_of_add_mod hp v.isLt hsum
    apply Prod.ext
    · apply Fin.ext; exact hu_eq
    · apply Fin.ext; dsimp only [ψ, φ]; rw [hu_eq]; exact hv_eq
  have hright : ∀ rs : Fin p × Fin p, φ (ψ rs) = rs := by
    intro ⟨r', s'⟩
    let u := ((s' + p - (a.val * r') % p) * inv) % p
    let v := (r' + p - (b.val * u) % p) % p
    have hr_eq : (b.val * u + v) % p = r'.val := by
      dsimp only [v]
      rw [Nat.add_mod_mod]
      have hcomm : b.val * u + (r'.val + p - (b.val * u) % p) =
          (r'.val + p - (b.val * u) % p) + b.val * u := Nat.add_comm _ _
      rw [hcomm]
      exact mod_sub_add_cancel hp r'.isLt
    have hs_eq : (c.val * u + a.val * v) % p = s'.val := by
      have hcu : (c.val * u) % p = ((a.val * b.val + d) * u) % p := by
        rw [Nat.mul_mod, ← habd, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p), ← Nat.mul_mod]
      have hc_mod : (c.val * u + a.val * v) % p = ((a.val * b.val + d) * u + a.val * v) % p := by
        rw [Nat.add_mod, hcu, ← Nat.add_mod]
      rw [hc_mod]
      have halg : (a.val * b.val + d) * u + a.val * v = a.val * (b.val * u + v) + d * u := by grind
      rw [halg]
      have har_mod : (a.val * (b.val * u + v)) % p = (a.val * r'.val) % p := by
        rw [Nat.mul_mod, hr_eq, Nat.mul_mod a.val r'.val, Nat.mod_eq_of_lt r'.isLt]
      have h1 : (a.val * (b.val * u + v) + d * u) % p = (a.val * r'.val + d * u) % p := by
        rw [Nat.add_mod, har_mod, ← Nat.add_mod]
      rw [h1]
      have hdu : (d * u) % p = (s'.val + p - (a.val * r'.val) % p) % p := by
        have hstep1 : (d * u) % p = (d * ((s'.val + p - (a.val * r'.val) % p) * inv)) % p :=
          Nat.mul_mod_mod d ((s'.val + p - (a.val * r'.val) % p) * inv) p
        rw [hstep1]
        have hmul : d * ((s'.val + p - (a.val * r'.val) % p) * inv) =
            (d * inv) * (s'.val + p - (a.val * r'.val) % p) := by grind
        rw [hmul, Nat.mul_mod, hinv, Nat.one_mul, Nat.mod_mod_of_dvd _ (Nat.dvd_refl p)]
      rw [Nat.add_mod, hdu, ← Nat.add_mod]
      have hcomm : a.val * r'.val + (s'.val + p - (a.val * r'.val) % p) =
          (s'.val + p - (a.val * r'.val) % p) + a.val * r'.val := Nat.add_comm _ _
      rw [hcomm]
      exact mod_sub_add_cancel hp s'.isLt
    apply Prod.ext
    · apply Fin.ext; exact hr_eq
    · apply Fin.ext; exact hs_eq
  exact ⟨fun x y hxy => by rw [← hleft x, ← hleft y, hxy], fun y => ⟨ψ y, hright y⟩⟩

/-! ## 3. Intermediate Exponent Oracles & Exact Real/Ideal Equivalences -/

/-- Exponent-state real re-randomization oracle: stores `(a, b) : Fin order × Fin order`
explicitly so `g^(a*b)` is known algebraically on every state. -/
private def rerandRealOracle (G : Type) [grp : FiniteCyclicGroup G] (b : Bool) :
    OracleImpl (PubLoRSpec G G (G × G)) where
  stateType := Fin grp.order × Fin grp.order
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).map fun s => (a, s)
  queries q st :=
    match q with
    | .inl () => Dist.pure (grp.pow grp.gen st.1.val, st)
    | .inr p =>
      (Dist.uniformFin grp.order grp.order_pos).bind fun u =>
      (Dist.uniformFin grp.order grp.order_pos).map fun v =>
        let m := if b then p.2 else p.1
        let c₁ := grp.mul (grp.pow (grp.pow grp.gen st.2.val) u.val) (grp.pow grp.gen v.val)
        let c₂ := grp.mul m (grp.mul (grp.pow (grp.pow grp.gen (st.1.val * st.2.val)) u.val)
          (grp.pow (grp.pow grp.gen st.1.val) v.val))
        ((c₁, c₂), st)

/-- Exponent-state ideal re-randomization oracle: stores `(a, s, c) : Fin order × Fin order × Fin order`. -/
private def rerandIdealOracle (G : Type) [grp : FiniteCyclicGroup G] (b : Bool) :
    OracleImpl (PubLoRSpec G G (G × G)) where
  stateType := Fin grp.order × Fin grp.order × Fin grp.order
  initialState :=
    (Dist.uniformFin grp.order grp.order_pos).bind fun a =>
    (Dist.uniformFin grp.order grp.order_pos).bind fun s =>
    (Dist.uniformFin grp.order grp.order_pos).map fun c => (a, s, c)
  queries q st :=
    match q with
    | .inl () => Dist.pure (grp.pow grp.gen st.1.val, st)
    | .inr p =>
      (Dist.uniformFin grp.order grp.order_pos).bind fun u =>
      (Dist.uniformFin grp.order grp.order_pos).map fun v =>
        let m := if b then p.2 else p.1
        let c₁ := grp.mul (grp.pow (grp.pow grp.gen st.2.1.val) u.val) (grp.pow grp.gen v.val)
        let c₂ := grp.mul m (grp.mul (grp.pow (grp.pow grp.gen st.2.2.val) u.val)
          (grp.pow (grp.pow grp.gen st.1.val) v.val))
        ((c₁, c₂), st)

/-- Hop 1: `(elGamal G).indCpaPubOracle b ≈ rerandRealOracle G b` via randomized abstraction
and shift invariance of `v ↦ (s * u + v) % order`! -/
private theorem elGamal_indCpaPub_obsEq_rerandReal (G : Type) [grp : PrimeOrderCyclicGroup G] (b : Bool) :
    ObsEq ((elGamal G).indCpaPubOracle b) (rerandRealOracle G b) := by
  obs_eq_by_rand_abstraction (fun pk : G =>
    (Dist.uniformFin grp.order grp.order_pos).map fun s => (grp.log pk, s))
  constructor
  · simp only [PubEnc.indCpaPubOracle, elGamal, rerandRealOracle, FiniteCyclicGroup.uniformDist_scalar,
      Dist.bind_map]
    apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
    funext a
    simp only [grp.log_pow_gen]
  · intro q pk
    dsimp only [PubEnc.indCpaPubOracle, elGamal] at pk ⊢
    cases q with
    | inl u =>
      cases u
      simp only [rerandRealOracle, Dist.pure_bind, Dist.bind_map]
      apply congrArg (Dist.map · (Dist.uniformFin grp.order grp.order_pos))
      funext s
      dsimp only
      rw [grp.pow_gen_log]
    | inr p =>
      simp only [rerandRealOracle, FiniteCyclicGroup.uniformDist_scalar, bindSecond, Dist.bind_map, Dist.map_map]
      rw [dist_bind_map_comm (Dist.uniformFin grp.order grp.order_pos) (Dist.uniformFin grp.order grp.order_pos)]
      apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
      funext s
      let m := if b then p.2 else p.1
      have hinner : ∀ u : Fin grp.order,
          ((Dist.uniformFin grp.order grp.order_pos).map fun v =>
            ((grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
              grp.mul m (grp.mul (grp.pow (grp.pow grp.gen ((grp.log pk).val * s.val)) u.val)
                (grp.pow (grp.pow grp.gen (grp.log pk).val) v.val))),
              (grp.log pk, s))) =
          ((Dist.uniformFin grp.order grp.order_pos).map fun r =>
            ((grp.pow grp.gen r.val, grp.mul m (grp.pow pk r.val)), (grp.log pk, s))) := by
        intro u
        have hstep : ∀ v : Fin grp.order,
            (grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
             grp.mul m (grp.mul (grp.pow (grp.pow grp.gen ((grp.log pk).val * s.val)) u.val)
               (grp.pow (grp.pow grp.gen (grp.log pk).val) v.val))) =
            (grp.pow grp.gen ((s.val * u.val + v.val) % grp.order),
             grp.mul m (grp.pow pk ((s.val * u.val + v.val) % grp.order))) := by
          intro v
          apply Prod.ext
          · dsimp only
            rw [grp.pow_mul, ← grp.pow_add, ← grp.pow_mod]
          · dsimp only
            congr 1
            rw [grp.pow_mul, grp.pow_mul, ← grp.pow_add]
            have hmul : (grp.log pk).val * s.val * u.val + (grp.log pk).val * v.val =
                (grp.log pk).val * (s.val * u.val + v.val) := by grind
            rw [hmul]
            conv => rhs; rw [← grp.pow_gen_log pk]
            rw [grp.pow_mul]
            have hmod : ((grp.log pk).val * ((s.val * u.val + v.val) % grp.order)) % grp.order =
                ((grp.log pk).val * (s.val * u.val + v.val)) % grp.order := by
              rw [Nat.mul_mod, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), ← Nat.mul_mod]
            rw [← grp.pow_mod ((grp.log pk).val * _), ← grp.pow_mod ((grp.log pk).val * ((s.val * u.val + v.val) % grp.order)), hmod]
        have hfn : (fun v : Fin grp.order =>
            ((grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
              grp.mul m (grp.mul (grp.pow (grp.pow grp.gen ((grp.log pk).val * s.val)) u.val)
                (grp.pow (grp.pow grp.gen (grp.log pk).val) v.val))),
              (grp.log pk, s))) =
            (fun v : Fin grp.order =>
              ((grp.pow grp.gen ((s.val * u.val + v.val) % grp.order),
                grp.mul m (grp.pow pk ((s.val * u.val + v.val) % grp.order))), (grp.log pk, s))) := by
          funext v; congr 1; exact hstep v
        rw [hfn]
        have hcomp := (Dist.map_map
          (fun r : Fin grp.order => ((grp.pow grp.gen r.val, grp.mul m (grp.pow pk r.val)), (grp.log pk, s)))
          (fun v : Fin grp.order => (⟨(s.val * u.val + v.val) % grp.order, Nat.mod_lt _ grp.order_pos⟩ : Fin grp.order))
          (Dist.uniformFin grp.order grp.order_pos)).symm
        rw [hcomp, uniformFin_map_add grp.order grp.order_pos (s.val * u.val)]
      have hbindEq : ((Dist.uniformFin grp.order grp.order_pos).bind fun u =>
          (Dist.uniformFin grp.order grp.order_pos).map fun v =>
            ((grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
              grp.mul m (grp.mul (grp.pow (grp.pow grp.gen ((grp.log pk).val * s.val)) u.val)
                (grp.pow (grp.pow grp.gen (grp.log pk).val) v.val))),
              (grp.log pk, s))) =
          ((Dist.uniformFin grp.order grp.order_pos).map fun r =>
            ((grp.pow grp.gen r.val, grp.mul m (grp.pow pk r.val)), (grp.log pk, s))) := by
        have hf : (fun u : Fin grp.order =>
            (Dist.uniformFin grp.order grp.order_pos).map fun v =>
              ((grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
                grp.mul m (grp.mul (grp.pow (grp.pow grp.gen ((grp.log pk).val * s.val)) u.val)
                  (grp.pow (grp.pow grp.gen (grp.log pk).val) v.val))),
                (grp.log pk, s))) =
            (fun _ => (Dist.uniformFin grp.order grp.order_pos).map fun r =>
              ((grp.pow grp.gen r.val, grp.mul m (grp.pow pk r.val)), (grp.log pk, s))) := by
          funext u; exact hinner u
        rw [hf, Dist.bind_const]
      exact hbindEq.symm

/-- Hop 2: `rerandRealOracle G b ≈ (ddhTightRerandRed G b) ◇ ddhRealOracle G`. -/
private theorem rerandReal_obsEq_red (G : Type) [grp : FiniteCyclicGroup G] (b : Bool) :
    ObsEq (rerandRealOracle G b) ((ddhTightRerandRed (Op := Op) G b).apply evalOp (ddhRealOracle G)) := by
  obs_eq_by_abstraction (fun st : Fin grp.order × Fin grp.order =>
    let t := (grp.pow grp.gen st.1.val, grp.pow grp.gen st.2.val, grp.pow grp.gen (st.1.val * st.2.val))
    (t, t))
  constructor
  · simp only [rerandRealOracle, OracleReduction.apply, ddhTightRerandRed, ddhRealOracle,
      AdversaryComp.query, Dist.map_bind, Dist.map_map]
    rfl
  · intro q ⟨a, s⟩
    cases q with
    | inl u => cases u; rfl
    | inr p => rfl

/-- Hop 3: `rerandIdealOracle G b ≈ (ddhTightRerandRed G b) ◇ ddhIdealOracle G`. -/
private theorem rerandIdeal_obsEq_red (G : Type) [grp : FiniteCyclicGroup G] (b : Bool) :
    ObsEq (rerandIdealOracle G b) ((ddhTightRerandRed (Op := Op) G b).apply evalOp (ddhIdealOracle G)) := by
  obs_eq_by_abstraction (fun st : Fin grp.order × Fin grp.order × Fin grp.order =>
    let t := (grp.pow grp.gen st.1.val, grp.pow grp.gen st.2.1.val, grp.pow grp.gen st.2.2.val)
    (t, t))
  constructor
  · simp only [rerandIdealOracle, OracleReduction.apply, ddhTightRerandRed, ddhIdealOracle,
      AdversaryComp.query, Dist.map_bind, Dist.map_map]
    rfl
  · intro q ⟨a, s, c⟩
    cases q with
    | inl u => cases u; rfl
    | inr p => rfl

/-! ## 4. Information-Theoretic Core: `ObsClose (rerandIdeal false) (rerandIdeal true) .top (1 / |G|)` -/

/-- Whenever `c ≠ (a * s) % order` in a `PrimeOrderCyclicGroup G`, the re-randomized ciphertext
`((g^s)^u · g^v, m · (g^c)^u · (g^a)^v)` is **exact uniform** in `G × G` — completely independent of `m`! -/
private theorem rerandIdeal_query_uniform (G : Type) [grp : PrimeOrderCyclicGroup G]
    (a s c : Fin grp.order) (hne : c.val ≠ (a.val * s.val) % grp.order) (m : G) :
    ((Dist.uniformFin grp.order grp.order_pos).bind fun u =>
     (Dist.uniformFin grp.order grp.order_pos).map fun v =>
       (grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
        grp.mul m (grp.mul (grp.pow (grp.pow grp.gen c.val) u.val)
          (grp.pow (grp.pow grp.gen a.val) v.val)))) =
    ComputableSample.uniformDist (G × G) := by
  let φ : Fin grp.order × Fin grp.order → Fin grp.order × Fin grp.order := fun uv =>
    (⟨(s.val * uv.1.val + uv.2.val) % grp.order, Nat.mod_lt _ grp.order_pos⟩,
     ⟨(c.val * uv.1.val + a.val * uv.2.val) % grp.order, Nat.mod_lt _ grp.order_pos⟩)
  have hbij := linear_rerand_bijective grp.order_pos grp.mul_inv_mod a s c hne
  -- Rewrite LHS as `(uniformDist (Fin order × Fin order)).map (enc_pair ∘ φ)`!
  have hpair : ((Dist.uniformFin grp.order grp.order_pos).bind fun u =>
      (Dist.uniformFin grp.order grp.order_pos).map fun v =>
        (grp.mul (grp.pow (grp.pow grp.gen s.val) u.val) (grp.pow grp.gen v.val),
         grp.mul m (grp.mul (grp.pow (grp.pow grp.gen c.val) u.val)
           (grp.pow (grp.pow grp.gen a.val) v.val)))) =
      ((ComputableSample.uniformDist (Fin grp.order × Fin grp.order)).map φ).map
        (fun rs => (grp.pow grp.gen rs.1.val, grp.mul m (grp.pow grp.gen rs.2.val))) := by
    rw [Dist.map_map, ComputableSample.uniformDist_prod, FiniteCyclicGroup.uniformDist_scalar,
      Dist.map_bind]
    apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
    funext u
    rw [Dist.map_map]
    apply congrArg (Dist.map · (Dist.uniformFin grp.order grp.order_pos))
    funext v
    apply Prod.ext
    · dsimp only [φ]; rw [grp.pow_mul, ← grp.pow_add, ← grp.pow_mod]
    · dsimp only [φ]
      congr 1
      rw [grp.pow_mul, grp.pow_mul, ← grp.pow_add, ← grp.pow_mod]
  rw [hpair, ComputableSample.uniformDist_map_bijective φ hbij.1 hbij.2]
  rw [ComputableSample.uniformDist_prod (Fin grp.order) (Fin grp.order),
    ComputableSample.uniformDist_prod G G, FiniteCyclicGroup.uniformDist_scalar, Dist.map_bind]
  rw [← FiniteCyclicGroup.uniformFin_map_pow_gen, Dist.bind_map]
  apply congrArg (Dist.bind (Dist.uniformFin grp.order grp.order_pos))
  funext r'
  rw [Dist.map_map]
  have h2 : (Dist.uniformFin grp.order grp.order_pos).map
      (fun s' : Fin grp.order => (grp.pow grp.gen r'.val, grp.mul m (grp.pow grp.gen s'.val))) =
      ((Dist.uniformFin grp.order grp.order_pos).map (fun s' => grp.pow grp.gen s'.val)).map
        (fun h => (grp.pow grp.gen r'.val, grp.mul m h)) := by
    rw [Dist.map_map]
  rw [h2, FiniteCyclicGroup.uniformFin_map_pow_gen]
  have h3 : ((ComputableSample.uniformDist G).map fun h => (grp.pow grp.gen r'.val, grp.mul m h)) =
      ((ComputableSample.uniformDist G).map (fun h => grp.mul m h)).map
        (fun h => (grp.pow grp.gen r'.val, h)) := by
    rw [Dist.map_map]
  rw [h3, FiniteCyclicGroup.uniformDist_mul_left m]

/-- **Unbounded-Query Information-Theoretic Core**:
`ObsClose (rerandIdealOracle G false) (rerandIdealOracle G true) .top (1 / grp.order)`!
Proved via `obsClose_top_of_statisticalCoupling` with `init_err = 1 / grp.order` and `step_err = 0`. -/
private theorem rerandIdeal_obsClose_top (G : Type) [grp : PrimeOrderCyclicGroup G] :
    ObsClose (rerandIdealOracle G false) (rerandIdealOracle G true) .top
      ((1 : Rat) / (grp.order : Rat)) := by
  let isGood : (Fin grp.order × Fin grp.order × Fin grp.order) →
      (Fin grp.order × Fin grp.order × Fin grp.order) → Bool := fun st₁ st₂ =>
    (st₁.1 == st₂.1) && (st₁.2.1 == st₂.2.1) && (st₁.2.2 == st₂.2.2) &&
    (st₁.2.2.val != (st₁.1.val * st₁.2.1.val) % grp.order)
  have hisGood_iff : ∀ st₁ st₂, isGood st₁ st₂ = true →
      st₁ = st₂ ∧ st₁.2.2.val ≠ (st₁.1.val * st₁.2.1.val) % grp.order := by
    intro ⟨a₁, s₁, c₁⟩ ⟨a₂, s₂, c₂⟩ hg
    simp only [isGood, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hg
    rcases hg with ⟨⟨⟨rfl, rfl⟩, rfl⟩, hne⟩
    exact ⟨rfl, hne⟩
  let C : StatisticalCoupling (rerandIdealOracle G false) (rerandIdealOracle G true) := {
    good := isGood
    init := (rerandIdealOracle G false).initialState.map (fun st => (st, st))
    init_fst := by rw [Dist.map_map]; exact Dist.map_id _
    init_snd := by rw [Dist.map_map]; exact Dist.map_id _
    init_err := (1 : Rat) / (grp.order : Rat)
    init_good := by
      unfold Dist.probEvent
      rw [Dist.expect_map]
      dsimp only [rerandIdealOracle, isGood]
      simp only [Dist.expect_bind, Dist.expect_map, beq_self_eq_true, Bool.true_and]
      have hinner : ∀ a s : Fin grp.order,
          (Dist.uniformFin grp.order grp.order_pos).expect
            (fun c => if !(c.val != (a.val * s.val) % grp.order) then (1 : Rat) else 0) =
          (1 : Rat) / (grp.order : Rat) := by
        intro a s
        let badC : Fin grp.order := ⟨(a.val * s.val) % grp.order, Nat.mod_lt _ grp.order_pos⟩
        have hfn : (fun c : Fin grp.order =>
            if !(c.val != (a.val * s.val) % grp.order) then (1 : Rat) else 0) =
            (fun c : Fin grp.order => if c = badC then (1 : Rat) else 0) := by
          funext c
          by_cases hcb : c = badC
          · subst hcb; simp [badC]
          · have hne : c.val ≠ (a.val * s.val) % grp.order := fun heq => hcb (Fin.ext heq)
            simp [hcb, hne]
        rw [hfn, Dist.expect_uniformFin]
        have hsum : sumRat ((List.finRange grp.order).map fun c : Fin grp.order =>
            if c = badC then (1 : Rat) else 0) = 1 := by
          have hgen : ∀ (l : List (Fin grp.order)), l.Nodup →
              sumRat (l.map fun c => if c = badC then (1 : Rat) else 0) =
                if badC ∈ l then 1 else 0 := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons x tl ih =>
              intro hnd
              rcases List.nodup_cons.mp hnd with ⟨hxNot, hndTl⟩
              simp only [List.map_cons, sumRat, ih hndTl, List.mem_cons]
              by_cases hxb : x = badC
              · subst hxb
                simp only [↓reduceIte, hxNot, or_false]
                grind
              · have hne : badC ≠ x := fun h => hxb h.symm
                simp only [hxb, ↓reduceIte, hne, false_or]
                grind
          rw [hgen (List.finRange grp.order) (List.nodup_finRange grp.order)]
          simp [List.mem_finRange]
        rw [hsum]
      have h1 : (Dist.uniformFin grp.order grp.order_pos).expect (fun a =>
          (Dist.uniformFin grp.order grp.order_pos).expect fun s =>
          (Dist.uniformFin grp.order grp.order_pos).expect fun c =>
            if !(c.val != (a.val * s.val) % grp.order) then (1 : Rat) else 0) =
          (1 : Rat) / (grp.order : Rat) := by
        have hstep : ∀ a : Fin grp.order,
            (Dist.uniformFin grp.order grp.order_pos).expect (fun s =>
              (Dist.uniformFin grp.order grp.order_pos).expect fun c =>
                if !(c.val != (a.val * s.val) % grp.order) then (1 : Rat) else 0) =
            (1 : Rat) / (grp.order : Rat) := by
          intro a
          have hf : (fun s : Fin grp.order =>
              (Dist.uniformFin grp.order grp.order_pos).expect fun c =>
                if !(c.val != (a.val * s.val) % grp.order) then (1 : Rat) else 0) =
              (fun _ => (1 : Rat) / (grp.order : Rat)) := by
            funext s; exact hinner a s
          exact Eq.trans (congrArg (Dist.expect _) hf) (Dist.expect_const _ _)
        have hf2 : (fun a : Fin grp.order =>
            (Dist.uniformFin grp.order grp.order_pos).expect fun s =>
            (Dist.uniformFin grp.order grp.order_pos).expect fun c =>
              if !(c.val != (a.val * s.val) % grp.order) then (1 : Rat) else 0) =
            (fun _ => (1 : Rat) / (grp.order : Rat)) := by
          funext a; exact hstep a
        exact Eq.trans (congrArg (Dist.expect _) hf2) (Dist.expect_const _ _)
      change (Dist.uniformFin grp.order grp.order_pos).expect _ ≤ _
      rw [h1]
      exact Rat.le_refl
    step := fun q st₁ st₂ =>
      if isGood st₁ st₂ then
        match q with
        | .inl () => Dist.pure ((grp.pow grp.gen st₁.1.val, st₁), (grp.pow grp.gen st₁.1.val, st₁))
        | .inr _  => (ComputableSample.uniformDist (G × G)).map (fun c => ((c, st₁), (c, st₁)))
      else
        ((rerandIdealOracle G false).queries q st₁).bind fun r₁ =>
        ((rerandIdealOracle G true).queries q st₂).map fun r₂ => (r₁, r₂)
    step_fst := fun q st₁ st₂ => by
      by_cases hg : isGood st₁ st₂ = true
      · simp only [hg, ↓reduceIte]
        rcases hisGood_iff st₁ st₂ hg with ⟨rfl, hne⟩
        cases q with
        | inl u => cases u; rfl
        | inr p =>
          rw [Dist.map_map]
          have h := congrArg (Dist.map (fun c : G × G => (c, st₁)))
            (rerandIdeal_query_uniform G st₁.1 st₁.2.1 st₁.2.2 hne p.1)
          simp only [Dist.map_bind, Dist.map_map] at h
          exact h.symm
      · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, Dist.map_bind, Dist.map_map]
        have hconst : (fun r₁ : PubLoRSpec G G (G × G) q × (rerandIdealOracle G false).stateType =>
            Dist.map (fun _ => r₁) ((rerandIdealOracle G true).queries q st₂)) =
            (fun r₁ => Dist.pure r₁) := by
          funext r₁; exact dist_map_const _ r₁
        rw [hconst, Dist.bind_pure]
    step_snd := fun q st₁ st₂ => by
      by_cases hg : isGood st₁ st₂ = true
      · simp only [hg, ↓reduceIte]
        rcases hisGood_iff st₁ st₂ hg with ⟨rfl, hne⟩
        cases q with
        | inl u => cases u; rfl
        | inr p =>
          rw [Dist.map_map]
          have h := congrArg (Dist.map (fun c : G × G => (c, st₁)))
            (rerandIdeal_query_uniform G st₁.1 st₁.2.1 st₁.2.2 hne p.2)
          simp only [Dist.map_bind, Dist.map_map] at h
          exact h.symm
      · simp only [Bool.eq_false_iff.mpr hg, Bool.false_eq_true, ↓reduceIte, Dist.map_bind, Dist.map_map]
        have hmid : (fun _ : PubLoRSpec G G (G × G) q × (rerandIdealOracle G false).stateType =>
            Dist.map (fun a => a) ((rerandIdealOracle G true).queries q st₂)) =
            (fun _ => (rerandIdealOracle G true).queries q st₂) := by
          funext _; exact Dist.map_id _
        rw [hmid, Dist.bind_const]
    step_err := 0
    step_err_nonneg := Rat.le_refl
    step_good := fun q st₁ st₂ hg f _ _ hzero => by
      simp only [hg, ↓reduceIte]
      have hgood1 : isGood st₁ st₁ = true := by
        rcases hisGood_iff st₁ st₂ hg with ⟨rfl, _⟩
        exact hg
      cases q with
      | inl u =>
        cases u
        rw [Dist.expect_pure, hzero _ rfl hgood1]
        exact Rat.le_refl
      | inr p =>
        rw [Dist.expect_map]
        have hfn : (fun c : G × G => f ((c, st₁), (c, st₁))) = (fun _ => (0 : Rat)) := by
          funext c; exact hzero _ rfl hgood1
        rw [hfn, Dist.expect_const]
        exact Rat.le_refl
  }
  intro OpI' Op' evalOp' D' hD'
  exact obsClose_top_of_statisticalCoupling C rfl evalOp' D' hD'

/-! ## 5. End-to-End Proof Tree & Concrete Tight Security Theorem -/

/-- **Tight Weight-2 ElGamal `IND-CPA-Pub` Proof Tree (`ddh_elGamal_tight_indCpaPub_proof`)**:
proves `IndCpaPub (elGamal G)` from `DecisionalDH G` for **ALL** adversaries (`.top` unbounded
queries!) with constant weight `2` and statistical loss `1 / |G|`! -/
def ddh_elGamal_tight_indCpaPub_proof (G : Type) [grp : PrimeOrderCyclicGroup G] :
    IndProof evalOp
      (IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G))
      WinAssumptions.empty .top
      ((elGamal G).indCpaPubOracle false) ((elGamal G).indCpaPubOracle true) :=
  IndProof.trans (rerandRealOracle G false) .top
    (IndProof.ofObsEq (elGamal_indCpaPub_obsEq_rerandReal G false))
    (IndProof.trans ((ddhTightRerandRed G false).apply evalOp (ddhRealOracle G)) .top
      (IndProof.ofObsEq (rerandReal_obsEq_red G false))
      (IndProof.trans ((ddhTightRerandRed G false).apply evalOp (ddhIdealOracle G)) .top
        (IndProof.reductionTop (ddhTightRerandRed G false) .top (IndProof.assumption () .top))
        (IndProof.trans (rerandIdealOracle G false) .top
          (IndProof.ofObsEq (ObsClose.symm (rerandIdeal_obsEq_red G false)))
          (IndProof.trans (rerandIdealOracle G true) .top
            (IndProof.obsClose .top ((1 : Rat) / (grp.order : Rat))
              (rat_div_nonneg (by grind) (rat_natCast_nonneg grp.order))
              (rerandIdeal_obsClose_top G))
            (IndProof.trans ((ddhTightRerandRed G true).apply evalOp (ddhIdealOracle G)) .top
              (IndProof.ofObsEq (rerandIdeal_obsEq_red G true))
              (IndProof.trans ((ddhTightRerandRed G true).apply evalOp (ddhRealOracle G)) .top
                (IndProof.symm .top
                  (IndProof.reductionTop (ddhTightRerandRed G true) .top (IndProof.assumption () .top)))
                (IndProof.trans (rerandRealOracle G true) .top
                  (IndProof.ofObsEq (ObsClose.symm (rerandReal_obsEq_red G true)))
                  (IndProof.ofObsEq (ObsClose.symm (elGamal_indCpaPub_obsEq_rerandReal G true))))))))))

/-- Exact statistical loss of the tight ElGamal proof: `1 / |G|`. -/
theorem ddh_elGamal_tight_indCpaPub_statLoss (G : Type) [grp : PrimeOrderCyclicGroup G] :
    (compileInd (ddh_elGamal_tight_indCpaPub_proof (evalOp := evalOp) G)).statLoss =
    (1 : Rat) / (grp.order : Rat) := by
  dsimp only [ddh_elGamal_tight_indCpaPub_proof, compileInd, IndProof.ofObsEq, IndProof.reductionTop,
    IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
    IndReductionBundle.flip]
  grind

/-- **Tight ElGamal Master Security Theorem (`ddh_elGamal_tight_indCpaPub_security`)**:
For **EVERY** multi-message `IND-CPA-Pub` adversary `D` (with NO query bound at all!):
`unsignedAdvantage D (elGamal G).indCpaPubOracle false true`
`≤ 2 * unsignedAdvantage ((ddh_elGamal_tight_indCpaPub_red G).applyToAdversary D) ddhReal ddhIdeal + 1 / |G|`! -/
theorem ddh_elGamal_tight_indCpaPub_security (G : Type) [grp : PrimeOrderCyclicGroup G]
    (D : AdversaryComp Op (PubLoRSpec G G (G × G)) Bool) :
    unsignedAdvantage evalOp D ((elGamal G).indCpaPubOracle false) ((elGamal G).indCpaPubOracle true) ≤
    (2 : Rat) * unsignedAdvantage evalOp ((ddh_elGamal_tight_indCpaPub_red (Op := Op) G).applyToAdversary D)
      (ddhRealOracle G) (ddhIdealOracle G) +
    (1 : Rat) / (grp.order : Rat) := by
  have hsound := computationalSoundness_ind (ddh_elGamal_tight_indCpaPub_proof (evalOp := evalOp) G)
    D (Comp.QueryLe.top _ D)
  have hstat := ddh_elGamal_tight_indCpaPub_statLoss (evalOp := evalOp) G
  have hwin : (compileInd (ddh_elGamal_tight_indCpaPub_proof (evalOp := evalOp) G)).winSum evalOp D = 0 :=
    IndReductionBundle.winSum_empty _ _ _
  have hred : (compileInd (ddh_elGamal_tight_indCpaPub_proof (evalOp := evalOp) G)).indUnsignedSum evalOp D =
      (reductionFamilyWeightedAdvantage evalOp (ddh_elGamal_tight_indCpaPub_family (Op := Op) G) D
        (ddhRealOracle G) (ddhIdealOracle G)).abs := by
    dsimp only [IndReductionBundle.indUnsignedSum, IndAssumptions.single,
      ddh_elGamal_tight_indCpaPub_proof, compileInd, IndProof.ofObsEq, IndProof.reductionTop,
      IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
      IndReductionBundle.flip]
    simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
      reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty,
      reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_flip,
      reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
      signedAdvantage_oriented_false, signedAdvantage_oriented_true,
      signedAdvantage_identity_applyToAdversary, ddh_elGamal_tight_indCpaPub_family]
    have h0 : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [h0]; congr 1; grind
  have hcomb : (reductionFamilyWeightedAdvantage evalOp (ddh_elGamal_tight_indCpaPub_family (Op := Op) G) D
      (ddhRealOracle G) (ddhIdealOracle G)).abs =
      (2 : Rat) * unsignedAdvantage evalOp ((ddh_elGamal_tight_indCpaPub_red (Op := Op) G).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
    change (reductionFamilyWeightedAdvantage evalOp (ddh_elGamal_tight_indCpaPub_family (Op := Op) G) D _ _).abs =
      ((ddh_elGamal_tight_indCpaPub_family (Op := Op) G).weight : Rat) *
      unsignedAdvantage evalOp (((ddh_elGamal_tight_indCpaPub_family (Op := Op) G).combine (Nat.zero_lt_succ 1)).applyToAdversary D) _ _
    exact reductionFamilyWeightedAdvantage_abs_combine evalOp
      (ddh_elGamal_tight_indCpaPub_family (Op := Op) G) (Nat.zero_lt_succ 1) D _ _
  rw [hred, hcomb, hwin, hstat] at hsound
  grind

end ElGamalTightIndCpaPub

end ConstructiveReductions.Examples
