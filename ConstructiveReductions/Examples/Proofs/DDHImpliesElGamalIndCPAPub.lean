import ConstructiveReductions.Examples.Proofs.DDHImpliesElGamalOTUCPub
import ConstructiveReductions.Examples.Proofs.OTUCPubImpliesOneTimeSecrecy
import ConstructiveReductions.Examples.Proofs.OneTimeSecrecyImpliesIndCPAPub

/-!
# Case Study 7: Compositional End-to-End ElGamal `DDH → IND-CPA-Pub`

Hopscotch parity showcase (`DDHImpliesElGamalIndCPAPub`): composes three independently proven
reductions purely via `IndProof.subst` (zero re-proving!):
1. `DDH → OTUC-Pub(ElGamal)` (`ddh_elGamal_otuc_proof`, weight 1)
2. `OTUC-Pub(ElGamal) → OneTimeSecrecy(ElGamal)` (`otucPub_to_ots_proof`, weight 2)
3. `OneTimeSecrecy(ElGamal) → IndCpaPub(ElGamal)` (`ots_to_indCpaPub_proof`, weight `q`)

Compiles into a single standalone 0-`Classical.choice` DDH distinguisher `ddh_elGamal_indCpaPub_red`
of weight `2 * q` satisfying `adv(D, ElGamal IND-CPA-Pub) ≤ (2 * q) * adv(R(D), DDH)`!
-/

namespace ConstructiveReductions.Examples

section DdhElGamalIndCpaPub

variable {OpI : Type} {Op : OracleSpec OpI} {evalOp : OpEval Op}

/-- Step 1 of composition: `DDH → OneTimeSecrecy (elGamal G)` via `IndProof.subst`. -/
def ddh_elGamal_ots_proof (G : Type) [FiniteCyclicGroup G] :
    IndProof evalOp
      (IndAssumptions.empty ⊕ᵢ IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G))
      ((WinAssumptions.empty ⊕ᵥ WinAssumptions.empty) ⊕ᵥ WinAssumptions.empty) .top
      ((elGamal G).otsOracle false) ((elGamal G).otsOracle true) :=
  IndProof.subst
    (IndA := IndAssumptions.empty)
    (fun _ => ddh_elGamal_otuc_proof G)
    (IndProof.liftRight (IndA := IndAssumptions.empty) (WinA := WinAssumptions.empty)
      (otucPub_to_ots_proof (elGamal G)))

/-- **End-to-End Composed Proof**: `DDH → IndCpaPub (elGamal G)` for `q`-query adversaries,
built purely by substituting `ddh_elGamal_ots_proof` into `ots_to_indCpaPub_proof`! -/
def ddh_elGamal_indCpaPub_proof (G : Type) [FiniteCyclicGroup G] (q : Nat) :
    IndProof evalOp
      (IndAssumptions.empty ⊕ᵢ (IndAssumptions.empty ⊕ᵢ IndAssumptions.single (ddhRealOracle G) (ddhIdealOracle G)))
      ((WinAssumptions.empty ⊕ᵥ WinAssumptions.empty) ⊕ᵥ ((WinAssumptions.empty ⊕ᵥ WinAssumptions.empty) ⊕ᵥ WinAssumptions.empty))
      (.ofNat q)
      ((elGamal G).indCpaPubOracle false) ((elGamal G).indCpaPubOracle true) :=
  IndProof.subst
    (IndA := IndAssumptions.empty)
    (fun _ => ddh_elGamal_ots_proof G)
    (IndProof.liftRight (IndA := IndAssumptions.empty) (WinA := WinAssumptions.empty)
      (ots_to_indCpaPub_proof (elGamal G) q))

/-- Explicit standalone 0-`Classical.choice` reduction family of weight `2 * q` from
ElGamal `IndCpaPub` directly to `DecisionalDH G`! -/
def ddh_elGamal_indCpaPub_family (G : Type) [FiniteCyclicGroup G] (q : Nat) :
    ReductionFamily Op (DDHSpec G) (PubLoRSpec G G (G × G)) :=
  ReductionFamily.family q fun i =>
    ReductionFamily.precompose (otsToIndCpaPubStepRed (elGamal G) q i)
      (ReductionFamily.append
        (ReductionFamily.precompose (pubLorProjectRed G G (G × G) false)
          (ReductionFamily.single { red := ddhToElGamalRed G, flip := false }))
        (ReductionFamily.flip
          (ReductionFamily.precompose (pubLorProjectRed G G (G × G) true)
            (ReductionFamily.single { red := ddhToElGamalRed G, flip := false }))))

/-- Weight of `ddh_elGamal_indCpaPub_family G q` is `2 * q`. -/
theorem ddh_elGamal_indCpaPub_family_weight (G : Type) [FiniteCyclicGroup G] (q : Nat) :
    (ddh_elGamal_indCpaPub_family (Op := Op) G q).weight = 2 * q := by
  have hsum : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => 2) = 2 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ m ih => simp only [ReductionFamily.sumFinNat, ih]; omega
  exact hsum q

/-- Standalone 0-`Classical.choice` combined DDH distinguisher for ElGamal `IndCpaPub` (`0 < q`):
uniformly picks hybrid index `i ∈ {0, ..., q-1}` and orientation bit `b ∈ {false, true}`,
then runs the composed `ddhToElGamalRed ∘ pubLorProjectRed b ∘ otsToIndCpaPubStepRed i`! -/
def ddh_elGamal_indCpaPub_red (G : Type) [FiniteCyclicGroup G] (q : Nat) (hq : 0 < q) :
    WinReduction Op (DDHSpec G) (PubLoRSpec G G (G × G)) Bool Bool :=
  (ddh_elGamal_indCpaPub_family G q).combine
    (by rw [ddh_elGamal_indCpaPub_family_weight]; omega)

#audit_constructive ddh_elGamal_indCpaPub_red

/-- **End-to-End Concrete ElGamal IND-CPA-Pub Security Theorem**:
For every `q`-query adversary `D` (`0 < q`):
`adv(D, ElGamal IND-CPA-Pub) ≤ (2 * q) * adv(ddh_elGamal_indCpaPub_red D, DDH)`! -/
theorem ddh_elGamal_indCpaPub_security (G : Type) [FiniteCyclicGroup G] (q : Nat) (hq : 0 < q)
    (D : AdversaryComp Op (PubLoRSpec G G (G × G)) Bool) (hD : AdversaryQueryLe (.ofNat q) D) :
    unsignedAdvantage evalOp D ((elGamal G).indCpaPubOracle false) ((elGamal G).indCpaPubOracle true) ≤
    ((2 * q : Nat) : Rat) *
      unsignedAdvantage evalOp ((ddh_elGamal_indCpaPub_red (Op := Op) G q hq).applyToAdversary D)
        (ddhRealOracle G) (ddhIdealOracle G) := by
  -- Chain the three concrete security theorems directly (or via `computationalSoundness_ind` on
  -- the substituted proof) — let's prove exact advantage equivalence between `ddh_elGamal_indCpaPub_red`
  -- and the composed chain!
  have h1 := ots_to_indCpaPub_security (evalOp := evalOp) (elGamal G) q hq D hD
  -- Rewrite the RHS of `h1` using the exact sum over `i : Fin q`
  have hchain : (q : Rat) * unsignedAdvantage evalOp
        ((ots_to_indCpaPub_red (Op := Op) (elGamal G) q hq).applyToAdversary D)
        ((elGamal G).otsOracle false) ((elGamal G).otsOracle true) ≤
      ((2 * q : Nat) : Rat) *
        unsignedAdvantage evalOp ((ddh_elGamal_indCpaPub_red (Op := Op) G q hq).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G) := by
    -- Express BOTH sides as `|sumRat ...|`!
    have hL : (q : Rat) * unsignedAdvantage evalOp
          ((ots_to_indCpaPub_red (Op := Op) (elGamal G) q hq).applyToAdversary D)
          ((elGamal G).otsOracle false) ((elGamal G).otsOracle true) =
        (reductionFamilyWeightedAdvantage evalOp (ots_to_indCpaPub_family (Op := Op) (elGamal G) q) D
          ((elGamal G).otsOracle false) ((elGamal G).otsOracle true)).abs := by
      have hw : 0 < (ots_to_indCpaPub_family (Op := Op) (elGamal G) q).weight := by
        rw [ots_to_indCpaPub_family_weight]; exact hq
      have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp
        (ots_to_indCpaPub_family (Op := Op) (elGamal G) q) hw D
        ((elGamal G).otsOracle false) ((elGamal G).otsOracle true)
      rw [ots_to_indCpaPub_family_weight] at habs
      exact habs.symm
    have hR : ((2 * q : Nat) : Rat) * unsignedAdvantage evalOp
          ((ddh_elGamal_indCpaPub_red (Op := Op) G q hq).applyToAdversary D)
          (ddhRealOracle G) (ddhIdealOracle G) =
        (reductionFamilyWeightedAdvantage evalOp (ddh_elGamal_indCpaPub_family (Op := Op) G q) D
          (ddhRealOracle G) (ddhIdealOracle G)).abs := by
      have hw : 0 < (ddh_elGamal_indCpaPub_family (Op := Op) G q).weight := by
        rw [ddh_elGamal_indCpaPub_family_weight]; omega
      have habs := reductionFamilyWeightedAdvantage_abs_combine evalOp
        (ddh_elGamal_indCpaPub_family (Op := Op) G q) hw D
        (ddhRealOracle G) (ddhIdealOracle G)
      rw [ddh_elGamal_indCpaPub_family_weight] at habs
      exact habs.symm
    rw [hL, hR]
    -- In fact, the two signed sums are IDENTICAL! Let's prove exact equality!
    have hEq : reductionFamilyWeightedAdvantage evalOp (ots_to_indCpaPub_family (Op := Op) (elGamal G) q) D
          ((elGamal G).otsOracle false) ((elGamal G).otsOracle true) =
        reductionFamilyWeightedAdvantage evalOp (ddh_elGamal_indCpaPub_family (Op := Op) G q) D
          (ddhRealOracle G) (ddhIdealOracle G) := by
      unfold ots_to_indCpaPub_family ddh_elGamal_indCpaPub_family
      rw [reductionFamilyWeightedAdvantage_family, reductionFamilyWeightedAdvantage_family]
      apply sumRat_congr; intro i _
      rw [reductionFamilyWeightedAdvantage_single, signedAdvantage_oriented_false,
          reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_append,
          reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_flip,
          reductionFamilyWeightedAdvantage_precompose, reductionFamilyWeightedAdvantage_single,
          reductionFamilyWeightedAdvantage_single, signedAdvantage_oriented_false, signedAdvantage_oriented_false]
      -- Now use `computationalSoundness_ind_exact` on `otucPub_to_ots_proof` and `ddh_elGamal_otuc_proof`!
      let Dᵢ := (otsToIndCpaPubStepRed (Op := Op) (elGamal G) q i).applyToAdversary D
      have hOts := computationalSoundness_ind_exact (otucPub_to_ots_proof (evalOp := evalOp) (elGamal G))
        (fun ℓ => Empty.elim ℓ)
        (by dsimp only [otucPub_to_ots_proof, compileInd, IndReductionBundle.append,
              IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndReductionBundle.flip,
              IndProof.ofObsEq, IndProof.refl, IndProof.reductionTop]; grind)
        Dᵢ (Comp.QueryLe.top _ Dᵢ)
      have hOtuc : ∀ (D' : AdversaryComp Op (pairSpec Unit G G (Option (G × G))) Bool),
          signedAdvantage evalOp D' (elGamal G).otucPubReal (elGamal G).otucPubIdeal =
          signedAdvantage evalOp ((ddhToElGamalRed (Op := Op) G).applyToAdversary D')
            (ddhRealOracle G) (ddhIdealOracle G) := by
        intro D'
        have hEx := computationalSoundness_ind_exact (ddh_elGamal_otuc_proof (evalOp := evalOp) G)
          (fun ℓ => Empty.elim ℓ)
          (by dsimp only [ddh_elGamal_otuc_proof, compileInd, IndReductionBundle.append,
                IndReductionBundle.pureLoss, IndReductionBundle.precompose, IndProof.ofObsEq,
                IndProof.reductionTop]; grind)
          D' (Comp.QueryLe.top _ D')
        dsimp only [IndReductionBundle.indSignedSum, ddh_elGamal_otuc_proof, compileInd,
          IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
          IndAssumptions.single, IndProof.ofObsEq, IndProof.reductionTop] at hEx
        simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
          reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
          reductionFamilyWeightedAdvantage_single, OrientedReduction.identity, signedAdvantage_oriented_false,
          signedAdvantage_identity_applyToAdversary] at hEx
        grind
      dsimp only [IndReductionBundle.indSignedSum, otucPub_to_ots_proof, compileInd,
        IndReductionBundle.append, IndReductionBundle.pureLoss, IndReductionBundle.precompose,
        IndReductionBundle.flip, IndAssumptions.single, IndProof.ofObsEq, IndProof.refl,
        IndProof.reductionTop] at hOts
      simp only [List.map_cons, List.map_nil, sumRat_cons, sumRat_nil, ↓reduceDIte,
        reductionFamilyWeightedAdvantage_append, reductionFamilyWeightedAdvantage_empty, reductionFamilyWeightedAdvantage_precompose,
        reductionFamilyWeightedAdvantage_flip, reductionFamilyWeightedAdvantage_single, OrientedReduction.identity,
        signedAdvantage_oriented_false, signedAdvantage_identity_applyToAdversary] at hOts
      rw [hOtuc, hOtuc] at hOts
      change signedAdvantage evalOp Dᵢ _ _ = _
      grind
    rw [hEq]; exact Rat.le_refl
  exact Rat.le_trans h1 hchain

end DdhElGamalIndCpaPub

end ConstructiveReductions.Examples
