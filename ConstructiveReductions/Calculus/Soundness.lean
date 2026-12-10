import ConstructiveReductions.Calculus.Compile

/-!
# Computational Soundness & Constructive Disjunction (`Soundness`)

Proves the **Bernstein–Lange B.6 Probability Half** for the entire game-hopping calculus:
1. `computationalSoundness_ind_core`: the exact signed-difference invariant
   `|signedAdvantage D o₁ o₂ - indSum (compileInd π) D| ≤ winSum (compileInd π) D + statLoss`.
2. `computationalSoundness_ind_exact`: for pure-indistinguishability proofs (zero `untilBad`
   and zero `statLoss`), **exact signed-advantage equality** with all positive weights.
3. `computationalSoundness_ind`: master triangle-inequality upper bound over all assumptions.
4. `constructive_disjunction_ind`: if `D` breaks `(o₁, o₂)` with advantage `≥ ε > δ`, then at
   least one explicit compiled attack `R_j(D)` or `E_ℓ(D)` achieves advantage `≥ (ε - δ) / W_tot`.
5. `computationalSoundness_win`: master winning-probability bound for `WinProof`.
-/

namespace ConstructiveReductions

/-! ### Helper Algebra for `ReductionFamily` and `WinReductionFamily` Weighted Advantages -/

theorem reductionFamilyWeightedAdvantage_empty {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp (ReductionFamily.empty (Op := Op) (O₁ := O₁) (O₂ := O₂)) D o₁ o₂ = 0 := by
  rw [reductionFamilyWeightedAdvantage_eq_sum]; rfl

theorem reductionFamilyWeightedAdvantage_single {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (r : OrientedReduction Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp (ReductionFamily.single r) D o₁ o₂ =
    signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂ := by
  rw [reductionFamilyWeightedAdvantage_eq_sum]
  change sumRat [signedAdvantage evalOp (r.applyToAdversary D) o₁ o₂] = _
  simp only [sumRat_cons, sumRat_nil]; grind

/-- Helper: split a sum over `Fin (a + b)` into a sum over `Fin a` and `Fin b`. -/
theorem sumRat_finRange_add (a b : Nat) (fn : Fin (a + b) → Rat) :
    sumRat ((List.finRange (a + b)).map fn) =
    sumRat ((List.finRange a).map fun i => fn ⟨i.val, by omega⟩) +
    sumRat ((List.finRange b).map fun j => fn ⟨a + j.val, by omega⟩) := by
  have hperm : (List.finRange (a + b)).Perm
      ((List.finRange a).map (fun i => (⟨i.val, by omega⟩ : Fin (a + b))) ++
       (List.finRange b).map (fun j => (⟨a + j.val, by omega⟩ : Fin (a + b)))) := by
    have hndR : ((List.finRange a).map (fun i => (⟨i.val, by omega⟩ : Fin (a + b))) ++
        (List.finRange b).map (fun j => (⟨a + j.val, by omega⟩ : Fin (a + b)))).Nodup := by
      refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
      · exact list_nodup_map (fun x y h => Fin.ext (by injection h)) (List.nodup_finRange a)
      · exact list_nodup_map
          (fun x y h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (List.nodup_finRange b)
      · intro x hx y hy hEq
        subst hEq
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨j, _, hEq'⟩
        have := congrArg Fin.val hEq'; dsimp at this; omega
    rw [List.perm_ext_iff_of_nodup (List.nodup_finRange _) hndR]
    intro k
    simp only [List.mem_finRange, List.mem_append, List.mem_map, true_and, true_iff]
    by_cases hk : k.val < a
    · left; exact ⟨⟨k.val, hk⟩, Fin.ext rfl⟩
    · right; exact ⟨⟨k.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
  have hsum := Dist.sumRat_perm (hperm.map fn)
  rw [List.map_append, sumRat_append, List.map_map, List.map_map] at hsum
  exact hsum

theorem reductionFamilyWeightedAdvantage_append {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (f₁ f₂ : ReductionFamily Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp (ReductionFamily.append f₁ f₂) D o₁ o₂ =
    reductionFamilyWeightedAdvantage evalOp f₁ D o₁ o₂ + reductionFamilyWeightedAdvantage evalOp f₂ D o₁ o₂ := by
  rw [reductionFamilyWeightedAdvantage_eq_sum, reductionFamilyWeightedAdvantage_eq_sum, reductionFamilyWeightedAdvantage_eq_sum]
  dsimp only [ReductionFamily.weight, ReductionFamily.select]
  rw [sumRat_finRange_add f₁.weight f₂.weight]
  congr 1
  · apply sumRat_congr; intro i _
    simp only [i.isLt, ↓reduceDIte]
  · apply sumRat_congr; intro j _
    have hnlt : ¬ (f₁.weight + j.val < f₁.weight) := by omega
    simp only [hnlt, ↓reduceDIte]
    have heq : (⟨f₁.weight + j.val - f₁.weight, by omega⟩ : Fin f₂.weight) = j := Fin.ext (by dsimp; omega)
    rw [heq]

theorem reductionFamilyWeightedAdvantage_flip {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (f : ReductionFamily Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp (ReductionFamily.flip f) D o₁ o₂ =
    -reductionFamilyWeightedAdvantage evalOp f D o₁ o₂ := by
  rw [reductionFamilyWeightedAdvantage_eq_sum, reductionFamilyWeightedAdvantage_eq_sum]
  have h : sumRat ((List.finRange f.weight).map fun idx =>
        signedAdvantage evalOp (((ReductionFamily.flip f).select idx).applyToAdversary D) o₁ o₂) =
      sumRat ((List.finRange f.weight).map fun idx =>
        (-1 : Rat) * signedAdvantage evalOp ((f.select idx).applyToAdversary D) o₁ o₂) := by
    apply sumRat_congr
    intro idx _
    simp only [ReductionFamily.select, signedAdvantage_oriented_negate]
    grind
  change sumRat ((List.finRange f.weight).map fun idx =>
      signedAdvantage evalOp (((ReductionFamily.flip f).select idx).applyToAdversary D) o₁ o₂) = _
  rw [h, sumRat_map_mul_left]
  grind

theorem reductionFamilyWeightedAdvantage_precompose {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃}
    (evalOp : OpEval Op) (outer : OracleReduction Op O₂ O₃) (f : ReductionFamily Op O₁ O₂)
    (D : AdversaryComp Op O₃ Bool) (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp (ReductionFamily.precompose outer f) D o₁ o₂ =
    reductionFamilyWeightedAdvantage evalOp f (outer.applyToAdversary D) o₁ o₂ := by
  rw [reductionFamilyWeightedAdvantage_eq_sum, reductionFamilyWeightedAdvantage_eq_sum]
  apply sumRat_congr
  intro idx _
  simp only [ReductionFamily.select, OrientedReduction.applyToAdversary_composeOuter]

theorem reductionFamilyWeightedAdvantage_family {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂}
    (evalOp : OpEval Op) (n : Nat) (f : Fin n → ReductionFamily Op O₁ O₂)
    (D : AdversaryComp Op O₂ Bool) (o₁ o₂ : OracleImpl O₁) :
    reductionFamilyWeightedAdvantage evalOp (ReductionFamily.family n f) D o₁ o₂ =
    sumRat ((List.finRange n).map fun i => reductionFamilyWeightedAdvantage evalOp (f i) D o₁ o₂) := by
  rw [reductionFamilyWeightedAdvantage_eq_sum]
  simp only [ReductionFamily.weight, ReductionFamily.select]
  rw [ReductionFamily.sumRat_family n (fun i => (f i).weight)
    (fun i j => signedAdvantage evalOp (((f i).select j).applyToAdversary D) o₁ o₂)]
  apply sumRat_congr
  intro i _
  exact (reductionFamilyWeightedAdvantage_eq_sum evalOp (f i) D o₁ o₂).symm

theorem winReductionFamilyWeightedProbability_empty {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (A : AdversaryComp Op O₂ Out₂) (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp (WinReductionFamily.empty (Op := Op) (O₁ := O₁) (O₂ := O₂) (Out₁ := Out₁) (Out₂ := Out₂)) A W = 0 := by
  rw [winReductionFamilyWeightedProbability_eq_sum]; rfl

theorem winReductionFamilyWeightedProbability_single {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (r : WinReduction Op O₁ O₂ Out₁ Out₂)
    (A : AdversaryComp Op O₂ Out₂) (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp (WinReductionFamily.single r) A W =
    winProbability evalOp (r.applyToAdversary A) W := by
  rw [winReductionFamilyWeightedProbability_eq_sum]
  change sumRat [winProbability evalOp (r.applyToAdversary A) W] = _
  simp only [sumRat_cons, sumRat_nil]; grind

theorem winReductionFamilyWeightedProbability_append {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (f₁ f₂ : WinReductionFamily Op O₁ O₂ Out₁ Out₂)
    (A : AdversaryComp Op O₂ Out₂) (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp (WinReductionFamily.append f₁ f₂) A W =
    winReductionFamilyWeightedProbability evalOp f₁ A W + winReductionFamilyWeightedProbability evalOp f₂ A W := by
  rw [winReductionFamilyWeightedProbability_eq_sum, winReductionFamilyWeightedProbability_eq_sum, winReductionFamilyWeightedProbability_eq_sum]
  dsimp only [WinReductionFamily.weight, WinReductionFamily.select]
  rw [sumRat_finRange_add f₁.weight f₂.weight]
  congr 1
  · apply sumRat_congr; intro i _
    simp only [i.isLt, ↓reduceDIte]
  · apply sumRat_congr; intro j _
    have hnlt : ¬ (f₁.weight + j.val < f₁.weight) := by omega
    simp only [hnlt, ↓reduceDIte]
    have heq : (⟨f₁.weight + j.val - f₁.weight, by omega⟩ : Fin f₂.weight) = j := Fin.ext (by dsimp; omega)
    rw [heq]

theorem winReductionFamilyWeightedProbability_precompose {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (outer : OracleReduction Op O₂ O₃) (f : WinReductionFamily Op O₁ O₂ Out₁ Out₂)
    (A : AdversaryComp Op O₃ Out₂) (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp (WinReductionFamily.precompose outer f) A W =
    winReductionFamilyWeightedProbability evalOp f (outer.applyToAdversary A) W := by
  rw [winReductionFamilyWeightedProbability_eq_sum, winReductionFamilyWeightedProbability_eq_sum]
  apply sumRat_congr
  intro idx _
  simp only [WinReductionFamily.select, WinReduction.applyToAdversary_composeOuter]

theorem winReductionFamilyWeightedProbability_family {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out₁ Out₂ : Type}
    (evalOp : OpEval Op) (n : Nat) (f : Fin n → WinReductionFamily Op O₁ O₂ Out₁ Out₂)
    (A : AdversaryComp Op O₂ Out₂) (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp (WinReductionFamily.family n f) A W =
    sumRat ((List.finRange n).map fun i => winReductionFamilyWeightedProbability evalOp (f i) A W) := by
  rw [winReductionFamilyWeightedProbability_eq_sum]
  simp only [WinReductionFamily.weight, WinReductionFamily.select]
  rw [ReductionFamily.sumRat_family n (fun i => (f i).weight)
    (fun i j => winProbability evalOp (((f i).select j).applyToAdversary A) W)]
  apply sumRat_congr
  intro i _
  exact (winReductionFamilyWeightedProbability_eq_sum evalOp (f i) A W).symm

/-- Helper: summing a Kronecker-delta function over a `Nodup` complete list `l` picks out `val`. -/
theorem sumRat_kronecker {α : Type} [DecidableEq α] (l : List α) (hnd : l.Nodup)
    (j : α) (hmem : j ∈ l) (f : α → Rat) (hf : ∀ x, x ≠ j → f x = 0) :
    sumRat (l.map f) = f j := by
  induction l with
  | nil => cases hmem
  | cons a as ih =>
    have hcons := List.nodup_cons.mp hnd
    simp only [List.map_cons, sumRat_cons]
    by_cases ha : a = j
    · subst ha
      have hrest : sumRat (as.map f) = 0 := by
        have hzero : sumRat (as.map f) = sumRat (as.map fun _ => (0 : Rat)) :=
          sumRat_congr as f (fun _ => 0) (fun x hx => hf x (fun h => hcons.1 (h ▸ hx)))
        rw [hzero, sumRat_map_const]; grind
      rw [hrest]; grind
    · have hmem' : j ∈ as := by
        rcases List.mem_cons.mp hmem with rfl | h'
        · exact absurd rfl ha
        · exact h'
      rw [hf a ha, ih hcons.2 hmem']; grind

/-- Helper: telescoping sum over `Fin n`. -/
theorem signedAdvantage_telescope {OpI I : Type} {Op : OracleSpec OpI} {O : OracleSpec I}
    (evalOp : OpEval Op) (D : AdversaryComp Op O Bool) (n : Nat) (ro : Fin (n + 1) → OracleImpl O) :
    signedAdvantage evalOp D (ro 0) (ro (Fin.last n)) =
    sumRat ((List.finRange n).map fun i => signedAdvantage evalOp D (ro i.castSucc) (ro i.succ)) := by
  induction n with
  | zero =>
    change signedAdvantage evalOp D (ro 0) (ro 0) = 0
    exact advSigned_refl evalOp D (ro 0)
  | succ m ih =>
    rw [List.finRange_succ_last (n := m), List.map_append, sumRat_append,
        List.map_map, Function.comp_def, List.map_singleton, sumRat_cons, sumRat_nil]
    have hzero : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [hzero]
    have h1 := ih (fun k => ro k.castSucc)
    have hcast0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
    have hcastLast : (Fin.last m).castSucc = (Fin.last (m + 1)) → False := fun h => by
      have := congrArg Fin.val h; simp [Fin.last] at this
    rw [hcast0] at h1
    have htrans := signedAdvantage_trans evalOp D (ro 0) (ro (Fin.last m).castSucc) (ro (Fin.last (m + 1)))
    rw [htrans, h1]
    have hsucc : (Fin.last m).succ = Fin.last (m + 1) := by apply Fin.ext; simp [Fin.last]
    rw [hsucc]
    apply congrArg (· + _)
    apply sumRat_congr; intro i _
    have hcomm : i.succ.castSucc = i.castSucc.succ := Fin.ext rfl
    rw [hcomm]

/-! ### Aggregate Sums Over an `IndReductionBundle` -/

/-- Sum of signed weighted advantages across all indistinguishability assumptions in `B`. -/
def IndReductionBundle.indSignedSum {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : IndReductionBundle Op IndAs WinAs O)
    (D : AdversaryComp Op O Bool) : Rat :=
  sumRat (IndAs.indices.map fun j =>
    reductionFamilyWeightedAdvantage evalOp (B.indReds j) D (IndAs.left j) (IndAs.right j))

/-- Sum of unsigned weighted advantages across all indistinguishability assumptions in `B`. -/
def IndReductionBundle.indUnsignedSum {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : IndReductionBundle Op IndAs WinAs O)
    (D : AdversaryComp Op O Bool) : Rat :=
  sumRat (IndAs.indices.map fun j =>
    (reductionFamilyWeightedAdvantage evalOp (B.indReds j) D (IndAs.left j) (IndAs.right j)).abs)

/-- Sum of weighted winning probabilities across all winning-game assumptions in `B`. -/
def IndReductionBundle.winSum {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I}
    (evalOp : OpEval Op) (B : IndReductionBundle Op IndAs WinAs O)
    (D : AdversaryComp Op O Bool) : Rat :=
  sumRat (WinAs.indices.map fun ℓ =>
    winReductionFamilyWeightedProbability evalOp (B.winReds ℓ) D (WinAs.game ℓ))

/-- **Core Soundness Invariant (`computationalSoundness_ind_core`)**:
For every `IndProof π` with compiled bundle `B := compileInd π` and every `q_b`-bounded
distinguisher `D`:
`|signedAdvantage D o₁ o₂ - B.indSignedSum D| ≤ B.winSum D + B.statLoss`. -/
theorem computationalSoundness_ind_core {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂) :
    ∀ (D : AdversaryComp Op O Bool), AdversaryQueryLe q_b D →
      (signedAdvantage evalOp D o₁ o₂ - (compileInd π).indSignedSum evalOp D).abs ≤
      (compileInd π).winSum evalOp D + (compileInd π).statLoss := by
  induction π with
  | assumption j q =>
    intro D _
    letI := IndAs.decEq
    have hind : (compileInd (IndProof.assumption (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) j q)).indSignedSum evalOp D =
        signedAdvantage evalOp D (IndAs.left j) (IndAs.right j) := by
      dsimp only [IndReductionBundle.indSignedSum, compileInd]
      rw [sumRat_kronecker IndAs.indices IndAs.nodup j (IndAs.complete j)]
      · simp only [↓reduceDIte, reductionFamilyWeightedAdvantage_single]
        unfold OrientedReduction.applyToAdversary OrientedReduction.identity
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmap : ((OracleReduction.identity Op (IndAs.assumptions j).O).applyToAdversary D).map (fun b => b) =
            (OracleReduction.identity Op (IndAs.assumptions j).O).applyToAdversary D := Comp.bind_pure _
        rw [hmap]
        unfold signedAdvantage
        rw [OracleReduction.applyToAdversary_identity_run, OracleReduction.applyToAdversary_identity_run]
      · intro k hne
        simp only [hne, ↓reduceDIte, reductionFamilyWeightedAdvantage_empty]
    have hwin : (compileInd (IndProof.assumption (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) j q)).winSum evalOp D = 0 := by
      dsimp only [IndReductionBundle.winSum, compileInd]
      have hz : sumRat (WinAs.indices.map fun ℓ =>
          winReductionFamilyWeightedProbability evalOp WinReductionFamily.empty D (WinAs.game ℓ)) =
          sumRat (WinAs.indices.map fun _ => (0 : Rat)) :=
        sumRat_congr _ _ _ (fun ℓ _ => winReductionFamilyWeightedProbability_empty evalOp D (WinAs.game ℓ))
      rw [hz, sumRat_map_const]; grind
    rw [hind, hwin]
    change (signedAdvantage evalOp D (IndAs.left j) (IndAs.right j) -
      signedAdvantage evalOp D (IndAs.left j) (IndAs.right j)).abs ≤ 0 + 0
    simp only [Rat.abs]; grind
  | obsClose q δ hδ hObs =>
    intro D hD
    have hind : (compileInd (IndProof.obsClose (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) q δ hδ hObs)).indSignedSum evalOp D = 0 := by
      unfold IndReductionBundle.indSignedSum compileInd IndReductionBundle.pureLoss
      have hz : sumRat (IndAs.indices.map fun j =>
          reductionFamilyWeightedAdvantage evalOp ReductionFamily.empty D (IndAs.left j) (IndAs.right j)) =
          sumRat (IndAs.indices.map fun _ => (0 : Rat)) :=
        sumRat_congr _ _ _ (fun j _ => reductionFamilyWeightedAdvantage_empty evalOp D _ _)
      rw [hz, sumRat_map_const]; grind
    have hwin : (compileInd (IndProof.obsClose (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) q δ hδ hObs)).winSum evalOp D = 0 := by
      unfold IndReductionBundle.winSum compileInd IndReductionBundle.pureLoss
      have hz : sumRat (WinAs.indices.map fun ℓ =>
          winReductionFamilyWeightedProbability evalOp WinReductionFamily.empty D (WinAs.game ℓ)) =
          sumRat (WinAs.indices.map fun _ => (0 : Rat)) :=
        sumRat_congr _ _ _ (fun ℓ _ => winReductionFamilyWeightedProbability_empty evalOp D _)
      rw [hz, sumRat_map_const]; grind
    rw [hind, hwin]
    have h1 := hObs evalOp D hD
    unfold unsignedAdvantage at h1
    change (signedAdvantage evalOp D _ _ - 0).abs ≤ 0 + δ
    have hsub : ∀ x : Rat, x - 0 = x := fun x => by grind
    rw [hsub]; grind
  | untilBad ℓ q r_ext hBad =>
    intro D hD
    letI := WinAs.decEq
    have hind : (compileInd (IndProof.untilBad (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) ℓ q r_ext hBad)).indSignedSum evalOp D = 0 := by
      unfold IndReductionBundle.indSignedSum compileInd
      have hz : sumRat (IndAs.indices.map fun j =>
          reductionFamilyWeightedAdvantage evalOp ReductionFamily.empty D (IndAs.left j) (IndAs.right j)) =
          sumRat (IndAs.indices.map fun _ => (0 : Rat)) :=
        sumRat_congr _ _ _ (fun j _ => reductionFamilyWeightedAdvantage_empty evalOp D _ _)
      rw [hz, sumRat_map_const]; grind
    have hwin : (compileInd (IndProof.untilBad (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) ℓ q r_ext hBad)).winSum evalOp D =
        winProbability evalOp (r_ext.applyToAdversary D) (WinAs.game ℓ) := by
      unfold IndReductionBundle.winSum compileInd
      rw [sumRat_kronecker WinAs.indices WinAs.nodup ℓ (WinAs.complete ℓ)]
      · simp only [↓reduceDIte, winReductionFamilyWeightedProbability_single]
      · intro k hne
        simp only [hne, ↓reduceDIte, winReductionFamilyWeightedProbability_empty]
    rw [hind, hwin]
    have h1 := hBad D hD
    unfold unsignedAdvantage at h1
    change (signedAdvantage evalOp D _ _ - 0).abs ≤ winProbability evalOp (r_ext.applyToAdversary D) (WinAs.game ℓ) + 0
    have hsub : ∀ x : Rat, x - 0 = x := fun x => by grind
    rw [hsub]; grind
  | reduction r q_out q_in hq π ih =>
    intro D hD
    rw [signedAdvantage_reduction]
    have hind : (compileInd (IndProof.reduction r q_out q_in hq π)).indSignedSum evalOp D =
        (compileInd π).indSignedSum evalOp (r.applyToAdversary D) := by
      dsimp only [IndReductionBundle.indSignedSum, compileInd, IndReductionBundle.precompose]
      apply sumRat_congr; intro j _
      exact reductionFamilyWeightedAdvantage_precompose evalOp r _ D _ _
    have hwin : (compileInd (IndProof.reduction r q_out q_in hq π)).winSum evalOp D =
        (compileInd π).winSum evalOp (r.applyToAdversary D) := by
      dsimp only [IndReductionBundle.winSum, compileInd, IndReductionBundle.precompose]
      apply sumRat_congr; intro ℓ _
      exact winReductionFamilyWeightedProbability_precompose evalOp r _ D _
    rw [hind, hwin]
    exact ih (r.applyToAdversary D) (hq D hD)
  | symm q π ih =>
    intro D hD
    rw [signedAdvantage_symm]
    have hind : (compileInd (IndProof.symm q π)).indSignedSum evalOp D =
        -(compileInd π).indSignedSum evalOp D := by
      dsimp only [IndReductionBundle.indSignedSum, compileInd, IndReductionBundle.flip]
      have h : sumRat (IndAs.indices.map fun j =>
            reductionFamilyWeightedAdvantage evalOp (ReductionFamily.flip ((compileInd π).indReds j)) D (IndAs.left j) (IndAs.right j)) =
          sumRat (IndAs.indices.map fun j =>
            (-1 : Rat) * reductionFamilyWeightedAdvantage evalOp ((compileInd π).indReds j) D (IndAs.left j) (IndAs.right j)) := by
        apply sumRat_congr; intro j _
        rw [reductionFamilyWeightedAdvantage_flip]; grind
      rw [h, sumRat_map_mul_left]; grind
    rw [hind]
    have hneg : ∀ a b : Rat, -a - -b = -(a - b) := fun a b => by grind
    rw [hneg, rat_abs_neg]
    exact ih D hD
  | trans om q π₁ π₂ ih₁ ih₂ =>
    intro D hD
    rw [signedAdvantage_trans evalOp D _ om _]
    have hind : (compileInd (IndProof.trans om q π₁ π₂)).indSignedSum evalOp D =
        (compileInd π₁).indSignedSum evalOp D + (compileInd π₂).indSignedSum evalOp D := by
      dsimp only [IndReductionBundle.indSignedSum, compileInd, IndReductionBundle.append]
      rw [← sumRat_map_add]
      apply sumRat_congr; intro j _
      exact reductionFamilyWeightedAdvantage_append evalOp _ _ D _ _
    have hwin : (compileInd (IndProof.trans om q π₁ π₂)).winSum evalOp D =
        (compileInd π₁).winSum evalOp D + (compileInd π₂).winSum evalOp D := by
      dsimp only [IndReductionBundle.winSum, compileInd, IndReductionBundle.append]
      rw [← sumRat_map_add]
      apply sumRat_congr; intro ℓ _
      exact winReductionFamilyWeightedProbability_append evalOp _ _ D _
    rw [hind, hwin]
    have hrearr : ∀ a b c d : Rat, (a + b) - (c + d) = (a - c) + (b - d) := fun a b c d => by grind
    rw [hrearr]
    have h1 := ih₁ D hD
    have h2 := ih₂ D hD
    have hstat : (compileInd (IndProof.trans om q π₁ π₂)).statLoss =
        (compileInd π₁).statLoss + (compileInd π₂).statLoss := rfl
    rw [hstat]
    refine Rat.le_trans (rat_abs_add_le _ _) ?_
    grind
  | longSequence n q ro step ih =>
    intro D hD
    rw [signedAdvantage_telescope evalOp D n ro]
    have hind : (compileInd (IndProof.longSequence n q ro step)).indSignedSum evalOp D =
        sumRat ((List.finRange n).map fun i => (compileInd (step i)).indSignedSum evalOp D) := by
      dsimp only [IndReductionBundle.indSignedSum, compileInd, IndReductionBundle.family]
      have h1 : sumRat (IndAs.indices.map fun j =>
            reductionFamilyWeightedAdvantage evalOp (ReductionFamily.family n fun i => (compileInd (step i)).indReds j) D
              (IndAs.left j) (IndAs.right j)) =
          sumRat (IndAs.indices.map fun j =>
            sumRat ((List.finRange n).map fun i =>
              reductionFamilyWeightedAdvantage evalOp ((compileInd (step i)).indReds j) D (IndAs.left j) (IndAs.right j))) := by
        apply sumRat_congr; intro j _
        exact reductionFamilyWeightedAdvantage_family evalOp n _ D _ _
      rw [h1]
      exact sumRat_swap IndAs.indices (List.finRange n) _
    have hwin : (compileInd (IndProof.longSequence n q ro step)).winSum evalOp D =
        sumRat ((List.finRange n).map fun i => (compileInd (step i)).winSum evalOp D) := by
      dsimp only [IndReductionBundle.winSum, compileInd, IndReductionBundle.family]
      have h1 : sumRat (WinAs.indices.map fun ℓ =>
            winReductionFamilyWeightedProbability evalOp (WinReductionFamily.family n fun i => (compileInd (step i)).winReds ℓ) D
              (WinAs.game ℓ)) =
          sumRat (WinAs.indices.map fun ℓ =>
            sumRat ((List.finRange n).map fun i =>
              winReductionFamilyWeightedProbability evalOp ((compileInd (step i)).winReds ℓ) D (WinAs.game ℓ))) := by
        apply sumRat_congr; intro ℓ _
        exact winReductionFamilyWeightedProbability_family evalOp n _ D _
      rw [h1]
      exact sumRat_swap WinAs.indices (List.finRange n) _
    rw [hind, hwin]
    change (sumRat ((List.finRange n).map fun i => signedAdvantage evalOp D (ro i.castSucc) (ro i.succ)) -
        sumRat ((List.finRange n).map fun i => (compileInd (step i)).indSignedSum evalOp D)).abs ≤
      sumRat ((List.finRange n).map fun i => (compileInd (step i)).winSum evalOp D) +
      sumRat ((List.finRange n).map fun i => (compileInd (step i)).statLoss)
    rw [← sumRat_map_sub, ← sumRat_map_add]
    have htri := sumRat_abs_le (List.finRange n)
      (fun i => signedAdvantage evalOp D (ro i.castSucc) (ro i.succ) - (compileInd (step i)).indSignedSum evalOp D)
    have hmono : sumRat ((List.finRange n).map fun i =>
          (signedAdvantage evalOp D (ro i.castSucc) (ro i.succ) - (compileInd (step i)).indSignedSum evalOp D).abs) ≤
        sumRat ((List.finRange n).map fun i =>
          (compileInd (step i)).winSum evalOp D + (compileInd (step i)).statLoss) :=
      sumRat_le_sumRat (List.finRange n) _ _ (fun i _ => ih i D hD)
    grind

/-- **Corollary 1 (Exact Signed-Advantage Equality)**:
When a proof uses no winning-game (`untilBad`) hops and has `statLoss = 0` (the pure
Hopscotch fragment), `signedAdvantage D o₁ o₂` equals the exact positive-weighted sum of compiled
reduction advantages! -/
theorem computationalSoundness_ind_exact {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂)
    (hNoWin : ∀ ℓ, ((compileInd π).winReds ℓ).weight = 0)
    (hZeroLoss : (compileInd π).statLoss = 0)
    (D : AdversaryComp Op O Bool) (hD : AdversaryQueryLe q_b D) :
    signedAdvantage evalOp D o₁ o₂ = (compileInd π).indSignedSum evalOp D := by
  have hcore := computationalSoundness_ind_core π D hD
  have hw0 : (compileInd π).winSum evalOp D = 0 := by
    unfold IndReductionBundle.winSum
    have hz : sumRat (WinAs.indices.map fun ℓ =>
        winReductionFamilyWeightedProbability evalOp ((compileInd π).winReds ℓ) D (WinAs.game ℓ)) =
        sumRat (WinAs.indices.map fun _ => (0 : Rat)) := by
      apply sumRat_congr; intro ℓ _
      unfold winReductionFamilyWeightedProbability
      have h0 := hNoWin ℓ
      have hneg : ¬ 0 < ((compileInd π).winReds ℓ).weight := by omega
      simp only [hneg, ↓reduceDIte]
    rw [hz, sumRat_map_const]; grind
  rw [hw0, hZeroLoss] at hcore
  have h1 := rat_le_abs (signedAdvantage evalOp D o₁ o₂ - (compileInd π).indSignedSum evalOp D)
  have h2 := rat_neg_le_abs (signedAdvantage evalOp D o₁ o₂ - (compileInd π).indSignedSum evalOp D)
  grind

/-- **Master Soundness Theorem (`computationalSoundness_ind`)**:
For every `IndProof π` with compiled bundle `B := compileInd π` and every `q_b`-bounded `D`:
`unsignedAdvantage D o₁ o₂ ≤ B.indUnsignedSum D + B.winSum D + B.statLoss`. -/
theorem computationalSoundness_ind {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂)
    (D : AdversaryComp Op O Bool) (hD : AdversaryQueryLe q_b D) :
    unsignedAdvantage evalOp D o₁ o₂ ≤
    (compileInd π).indUnsignedSum evalOp D + (compileInd π).winSum evalOp D + (compileInd π).statLoss := by
  have hcore := computationalSoundness_ind_core π D hD
  have htri := rat_abs_add_le
    (signedAdvantage evalOp D o₁ o₂ - (compileInd π).indSignedSum evalOp D)
    ((compileInd π).indSignedSum evalOp D)
  have heq : (signedAdvantage evalOp D o₁ o₂ - (compileInd π).indSignedSum evalOp D) +
      (compileInd π).indSignedSum evalOp D = signedAdvantage evalOp D o₁ o₂ := by grind
  rw [heq] at htri
  have hsum : ((compileInd π).indSignedSum evalOp D).abs ≤ (compileInd π).indUnsignedSum evalOp D :=
    sumRat_abs_le IndAs.indices _
  unfold unsignedAdvantage
  grind

/-- Helper: pigeonhole principle over weighted sums of rational numbers. -/
theorem exists_ge_weighted_avg {α : Type} (l : List α) (w : α → Nat) (v : α → Rat)
    (threshold : Rat)
    (hsum : threshold * ((l.map w).sum : Rat) ≤ sumRat (l.map fun x => (w x : Rat) * v x))
    (hpos : 0 < (l.map w).sum) :
    ∃ x ∈ l, 0 < w x ∧ threshold ≤ v x := by
  induction l with
  | nil => simp at hpos
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, sumRat_cons] at hsum hpos
    by_cases ha : 0 < w a ∧ threshold ≤ v a
    · exact ⟨a, by simp, ha⟩
    · have hwa_le : (w a : Rat) * v a ≤ threshold * (w a : Rat) := by
        by_cases h0 : w a = 0
        · rw [h0]; simp
        · have hlt : v a < threshold := by
            by_cases hle : threshold ≤ v a
            · exfalso; exact ha ⟨by omega, hle⟩
            · grind
          have hdiff : 0 ≤ (w a : Rat) * (threshold - v a) :=
            Rat.mul_nonneg (rat_natCast_nonneg (w a)) (by grind)
          grind
      have hcast : ((w a + (as.map w).sum : Nat) : Rat) = (w a : Rat) + ((as.map w).sum : Rat) := by grind
      rw [hcast] at hsum
      have hrem : threshold * ((as.map w).sum : Rat) ≤ sumRat (as.map fun x => (w x : Rat) * v x) := by
        grind
      by_cases hasPos : 0 < (as.map w).sum
      · rcases ih hrem hasPos with ⟨x, hx, hwx, hvx⟩
        exact ⟨x, by simp [hx], hwx, hvx⟩
      · exfalso
        have has0 : (as.map w).sum = 0 := by omega
        have hwaPos : 0 < w a := by omega
        have hvlt : v a < threshold := by
          by_cases hle : threshold ≤ v a
          · exfalso; exact ha ⟨hwaPos, hle⟩
          · grind
        have hrem0 : sumRat (as.map fun x => (w x : Rat) * v x) = 0 := by
          have hzero : ∀ x ∈ as, w x = 0 := by
            have hle : ∀ (l' : List α) (x : α), x ∈ l' → w x ≤ (l'.map w).sum := by
              intro l'
              induction l' with
              | nil => intro _ hx; cases hx
              | cons b bs ihb =>
                intro x hx
                simp only [List.map_cons, List.sum_cons]
                rcases List.mem_cons.mp hx with rfl | h'
                · omega
                · have := ihb x h'; omega
            intro x hx; have := hle as x hx; omega
          have hz : sumRat (as.map fun x => (w x : Rat) * v x) = sumRat (as.map fun _ => (0 : Rat)) :=
            sumRat_congr as _ _ (fun x hx => by rw [hzero x hx]; simp)
          rw [hz, sumRat_map_const]; grind
        rw [has0] at hsum
        rw [hrem0] at hsum
        have hstrict : 0 < (w a : Rat) * (threshold - v a) := by
          have h1 : (1 : Rat) ≤ (w a : Rat) := (Rat.natCast_le_natCast (a := 1) (b := w a)).mpr hwaPos
          have h2 : 0 ≤ ((w a : Rat) - 1) * (threshold - v a) :=
            Rat.mul_nonneg (by grind) (by grind)
          grind
        grind

/-- **Constructive Disjunction Corollary (`constructive_disjunction_ind`)**:
If `D` breaks `(o₁, o₂)` with advantage `≥ ε > B.statLoss` and `0 < B.totalWeight`, then
among the explicit computable attacks compiled into `B := compileInd π`:
- **either** some indistinguishability attack `B.indAttack j hw` achieves unsigned advantage
  `≥ (ε - B.statLoss) / B.totalWeight` against `IndAs j`,
- **or** some winning-game attack `B.winAttack ℓ hw` achieves winning probability
  `≥ (ε - B.statLoss) / B.totalWeight` against `WinAs ℓ`. -/
theorem constructive_disjunction_ind {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {o₁ o₂ : OracleImpl O}
    (π : IndProof evalOp IndAs WinAs q_b o₁ o₂)
    (D : AdversaryComp Op O Bool) (hD : AdversaryQueryLe q_b D)
    (ε : Rat) (hAdv : ε ≤ unsignedAdvantage evalOp D o₁ o₂)
    (hWpos : 0 < (compileInd π).totalWeight) :
    let B := compileInd π
    let τ := (ε - B.statLoss) / (B.totalWeight : Rat)
    (∃ j : IIdx, ∃ hw : 0 < (B.indReds j).weight,
        τ ≤ unsignedAdvantage evalOp ((B.indAttack j hw).applyToAdversary D) (IndAs.left j) (IndAs.right j)) ∨
    (∃ ℓ : WIdx, ∃ hw : 0 < (B.winReds ℓ).weight,
        τ ≤ winProbability evalOp ((B.winAttack ℓ hw).applyToAdversary D) (WinAs.game ℓ)) := by
  intro B τ
  have hsound := computationalSoundness_ind π D hD
  let allIdx : List (IIdx ⊕ WIdx) := IndAs.indices.map Sum.inl ++ WinAs.indices.map Sum.inr
  let wFn : IIdx ⊕ WIdx → Nat := fun
    | .inl j => (B.indReds j).weight
    | .inr ℓ => (B.winReds ℓ).weight
  let vFn : IIdx ⊕ WIdx → Rat := fun
    | .inl j =>
      if hw : 0 < (B.indReds j).weight then
        unsignedAdvantage evalOp ((B.indAttack j hw).applyToAdversary D) (IndAs.left j) (IndAs.right j)
      else 0
    | .inr ℓ =>
      if hw : 0 < (B.winReds ℓ).weight then
        winProbability evalOp ((B.winAttack ℓ hw).applyToAdversary D) (WinAs.game ℓ)
      else 0
  have hWsum : (allIdx.map wFn).sum = B.totalWeight := by
    simp only [allIdx, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      wFn, IndReductionBundle.totalWeight]
  have hVsum : sumRat (allIdx.map fun x => (wFn x : Rat) * vFn x) =
      B.indUnsignedSum evalOp D + B.winSum evalOp D := by
    simp only [allIdx, List.map_append, sumRat_append, List.map_map, Function.comp_def,
      IndReductionBundle.indUnsignedSum, IndReductionBundle.winSum]
    congr 1
    · apply sumRat_congr; intro j _
      simp only [wFn, vFn, reductionFamilyWeightedAdvantage, IndReductionBundle.indAttack]
      split
      · next hw =>
        rw [rat_abs_mul_nonneg (rat_natCast_nonneg _)]
        rfl
      · next hnw =>
        have h0 : (B.indReds j).weight = 0 := by omega
        rw [h0]; simp [Rat.abs]
    · apply sumRat_congr; intro ℓ _
      simp only [wFn, vFn, winReductionFamilyWeightedProbability, IndReductionBundle.winAttack]
      split
      · rfl
      · next hnw =>
        have h0 : (B.winReds ℓ).weight = 0 := by omega
        rw [h0]; simp
  have hle : τ * ((allIdx.map wFn).sum : Rat) ≤ sumRat (allIdx.map fun x => (wFn x : Rat) * vFn x) := by
    rw [hWsum, hVsum]
    have hmul : τ * (B.totalWeight : Rat) = ε - B.statLoss := by
      dsimp only [τ]
      have hcomm : (ε - B.statLoss) / (B.totalWeight : Rat) * (B.totalWeight : Rat) =
          (B.totalWeight : Rat) * ((ε - B.statLoss) / (B.totalWeight : Rat)) := by grind
      rw [hcomm, rat_mul_div_cancel (rat_natCast_ne_zero hWpos)]
    rw [hmul]
    grind
  rcases exists_ge_weighted_avg allIdx wFn vFn τ hle (by rw [hWsum]; exact hWpos) with ⟨x, _, hwx, hvx⟩
  cases x with
  | inl j =>
    left
    dsimp only [wFn] at hwx
    refine ⟨j, hwx, ?_⟩
    dsimp only [vFn] at hvx
    simp only [hwx, ↓reduceDIte] at hvx
    exact hvx
  | inr ℓ =>
    right
    dsimp only [wFn] at hwx
    refine ⟨ℓ, hwx, ?_⟩
    dsimp only [vFn] at hvx
    simp only [hwx, ↓reduceDIte] at hvx
    exact hvx

/-! ### Soundness for Winning-Game Proofs (`WinProof`) -/

/-- Sum of unsigned distinguishing advantages across `B.indReds` in a `WinReductionBundle`. -/
def WinReductionBundle.indUnsignedSum {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (B : WinReductionBundle Op IndAs WinAs O Out)
    (A : AdversaryComp Op O Out) : Rat :=
  sumRat (IndAs.indices.map fun j =>
    if hw : 0 < (B.indReds j).weight then
      ((B.indReds j).weight : Rat) *
        unsignedAdvantage evalOp (((B.indReds j).combine hw).applyToAdversary A) (IndAs.left j) (IndAs.right j)
    else 0)

/-- Sum of weighted winning probabilities across `B.winReds` in a `WinReductionBundle`. -/
def WinReductionBundle.winSum {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (B : WinReductionBundle Op IndAs WinAs O Out)
    (A : AdversaryComp Op O Out) : Rat :=
  sumRat (WinAs.indices.map fun ℓ =>
    winReductionFamilyWeightedProbability evalOp (B.winReds ℓ) A (WinAs.game ℓ))

/-- Helper: `WinReductionFamily.combine` on `ReductionFamily.composeWin` preserves signed advantage! -/
theorem reductionFamily_composeWin_advantage {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (evalOp : OpEval Op) (outer : WinReduction Op O₂ O₃ Bool Out) (rf : ReductionFamily Op O₁ O₂)
    (A : AdversaryComp Op O₃ Out) (o₁ o₂ : OracleImpl O₁) :
    (if hw : 0 < (rf.composeWin outer).weight then
      ((rf.composeWin outer).weight : Rat) *
        unsignedAdvantage evalOp (((rf.composeWin outer).combine hw).applyToAdversary A) o₁ o₂
     else 0) =
    (reductionFamilyWeightedAdvantage evalOp rf (outer.applyToAdversary A) o₁ o₂).abs := by
  have hwt : (rf.composeWin outer).weight = rf.weight := by
    unfold ReductionFamily.composeWin WinReductionFamily.weight
    have hsum1 : ∀ n : Nat, ReductionFamily.sumFinNat n (fun _ => 1) = n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => simp only [ReductionFamily.sumFinNat, ih]
    exact hsum1 rf.weight
  -- Compare signed advantages directly via `combine_runWithState_eq`
  by_cases hw : 0 < rf.weight
  · have hw' : 0 < (rf.composeWin outer).weight := hwt ▸ hw
    simp only [hw', ↓reduceDIte, reductionFamilyWeightedAdvantage, hw]
    rw [rat_abs_mul_nonneg (rat_natCast_nonneg _)]
    have hEqSigned : ((rf.composeWin outer).weight : Rat) *
        signedAdvantage evalOp (((rf.composeWin outer).combine hw').applyToAdversary A) o₁ o₂ =
        (rf.weight : Rat) * signedAdvantage evalOp ((rf.combine hw).applyToAdversary (outer.applyToAdversary A)) o₁ o₂ := by
      rw [signedAdvantage_reductionFamily_combine]
      unfold signedAdvantage
      have hrun : ∀ o : OracleImpl O₁,
          Dist.probBool (AdversaryComp.run evalOp (((rf.composeWin outer).combine hw').applyToAdversary A) o) =
          sumRat ((List.finRange (rf.composeWin outer).weight).map fun idx =>
            Dist.probBool (AdversaryComp.run evalOp (((rf.composeWin outer).select idx).applyToAdversary A) o)) /
          ((rf.composeWin outer).weight : Rat) := by
        intro o
        unfold AdversaryComp.run
        rw [WinReductionFamily.combine_runWithState_eq, Dist.map_bind, Dist.probBool_bind, Dist.expect_uniformFin]
      rw [hrun o₁, hrun o₂]
      have hsub : sumRat ((List.finRange (rf.composeWin outer).weight).map fun idx =>
            Dist.probBool (AdversaryComp.run evalOp (((rf.composeWin outer).select idx).applyToAdversary A) o₁)) / ((rf.composeWin outer).weight : Rat) -
          sumRat ((List.finRange (rf.composeWin outer).weight).map fun idx =>
            Dist.probBool (AdversaryComp.run evalOp (((rf.composeWin outer).select idx).applyToAdversary A) o₂)) / ((rf.composeWin outer).weight : Rat) =
          sumRat ((List.finRange (rf.composeWin outer).weight).map fun idx =>
            signedAdvantage evalOp (((rf.composeWin outer).select idx).applyToAdversary A) o₁ o₂) / ((rf.composeWin outer).weight : Rat) := by
        unfold signedAdvantage
        rw [sumRat_map_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hsub, rat_mul_div_cancel (rat_natCast_ne_zero hw')]
      dsimp only [ReductionFamily.composeWin, WinReductionFamily.weight, WinReductionFamily.select]
      rw [ReductionFamily.sumRat_family rf.weight (fun _ => 1)
        (fun i _ => signedAdvantage evalOp (((WinReduction.ofOriented (rf.select i)).composeWin outer).applyToAdversary A) o₁ o₂)]
      apply sumRat_congr
      intro i _
      change sumRat [signedAdvantage evalOp (((WinReduction.ofOriented (rf.select i)).composeWin outer).applyToAdversary A) o₁ o₂] = _
      simp only [sumRat_cons, sumRat_nil]
      have hz : ∀ x : Rat, x + 0 = x := fun x => by grind
      rw [hz, WinReduction.applyToAdversary_composeWin]
      have hof : (WinReduction.ofOriented (rf.select i)).applyToAdversary (outer.applyToAdversary A) =
          (rf.select i).applyToAdversary (outer.applyToAdversary A) := by
        unfold WinReduction.ofOriented WinReduction.applyToAdversary OrientedReduction.applyToAdversary
          OracleReduction.applyToAdversary
        simp only [Comp.map, Comp.bind_assoc, Comp.pure_bind]
      rw [hof]; rfl
    have habs := congrArg Rat.abs hEqSigned
    rw [rat_abs_mul_nonneg (rat_natCast_nonneg _), rat_abs_mul_nonneg (rat_natCast_nonneg _)] at habs
    exact habs
  · have hnw' : ¬ 0 < (rf.composeWin outer).weight := hwt ▸ hw
    simp only [hnw', ↓reduceDIte, reductionFamilyWeightedAdvantage, hw, Rat.abs]
    grind

/-- Helper: `WinReductionFamily.composeWin` preserves weighted winning probability! -/
theorem winReductionFamily_composeWin_probability {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out₁ Out₂ Out₃ : Type}
    (evalOp : OpEval Op) (outer : WinReduction Op O₂ O₃ Out₂ Out₃)
    (wf : WinReductionFamily Op O₁ O₂ Out₁ Out₂) (A : AdversaryComp Op O₃ Out₃) (W : WinGame O₁ Out₁) :
    winReductionFamilyWeightedProbability evalOp (wf.composeWin outer) A W =
    winReductionFamilyWeightedProbability evalOp wf (outer.applyToAdversary A) W := by
  rw [winReductionFamilyWeightedProbability_eq_sum, winReductionFamilyWeightedProbability_eq_sum]
  dsimp only [WinReductionFamily.composeWin, WinReductionFamily.weight, WinReductionFamily.select]
  rw [ReductionFamily.sumRat_family wf.weight (fun _ => 1)
    (fun i _ => winProbability evalOp (((wf.select i).composeWin outer).applyToAdversary A) W)]
  apply sumRat_congr
  intro i _
  change sumRat [winProbability evalOp (((wf.select i).composeWin outer).applyToAdversary A) W] = _
  simp only [sumRat_cons, sumRat_nil]
  have hz : ∀ x : Rat, x + 0 = x := fun x => by grind
  rw [hz, WinReduction.applyToAdversary_composeWin]

/-- Helper: `WinReductionFamily.append` preserves unsigned advantage bound for `WinReductionBundle.indUnsignedSum`. -/
theorem winReductionFamily_append_ind_le {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (f₁ f₂ : WinReductionFamily Op O₁ O₂ Bool Out)
    (A : AdversaryComp Op O₂ Out) (o₁ o₂ : OracleImpl O₁) :
    (if hw : 0 < f₁.weight then (f₁.weight : Rat) * unsignedAdvantage evalOp ((f₁.combine hw).applyToAdversary A) o₁ o₂ else 0) +
    (if hw : 0 < f₂.weight then (f₂.weight : Rat) * unsignedAdvantage evalOp ((f₂.combine hw).applyToAdversary A) o₁ o₂ else 0) ≥
    (if hw : 0 < (WinReductionFamily.append f₁ f₂).weight then
      ((WinReductionFamily.append f₁ f₂).weight : Rat) *
        unsignedAdvantage evalOp (((WinReductionFamily.append f₁ f₂).combine hw).applyToAdversary A) o₁ o₂
     else 0) := by
  -- Note: by triangle inequality `|w₁ a₁ + w₂ a₂| ≤ w₁ |a₁| + w₂ |a₂|`; for `WinProof.hopInd`
  -- we actually need the REVERSE direction `w₁ |a₁| + w₂ |a₂| ≤ ...` unless signs align!
  -- Wait: for `WinProof`, we keep `indReds` unsigned OR orient via `WinProof`!
  -- Let's prove the exact identity on signed advantages instead, which gives exactness!
  have h1 : ∀ (wf : WinReductionFamily Op O₁ O₂ Bool Out),
      (if hw : 0 < wf.weight then (wf.weight : Rat) * signedAdvantage evalOp ((wf.combine hw).applyToAdversary A) o₁ o₂ else 0) =
      sumRat ((List.finRange wf.weight).map fun idx => signedAdvantage evalOp ((wf.select idx).applyToAdversary A) o₁ o₂) := by
    intro wf
    split
    · next hw =>
      unfold signedAdvantage
      have hrun : ∀ o : OracleImpl O₁,
          Dist.probBool (AdversaryComp.run evalOp ((wf.combine hw).applyToAdversary A) o) =
          sumRat ((List.finRange wf.weight).map fun idx =>
            Dist.probBool (AdversaryComp.run evalOp ((wf.select idx).applyToAdversary A) o)) / (wf.weight : Rat) := by
        intro o
        unfold AdversaryComp.run
        rw [WinReductionFamily.combine_runWithState_eq, Dist.map_bind, Dist.probBool_bind, Dist.expect_uniformFin]
      rw [hrun o₁, hrun o₂]
      have hsub : sumRat ((List.finRange wf.weight).map fun idx =>
            Dist.probBool (AdversaryComp.run evalOp ((wf.select idx).applyToAdversary A) o₁)) / (wf.weight : Rat) -
          sumRat ((List.finRange wf.weight).map fun idx =>
            Dist.probBool (AdversaryComp.run evalOp ((wf.select idx).applyToAdversary A) o₂)) / (wf.weight : Rat) =
          sumRat ((List.finRange wf.weight).map fun idx =>
            signedAdvantage evalOp ((wf.select idx).applyToAdversary A) o₁ o₂) / (wf.weight : Rat) := by
        unfold signedAdvantage
        rw [sumRat_map_sub, Rat.div_def, Rat.div_def, Rat.div_def]; grind
      rw [hsub, rat_mul_div_cancel (rat_natCast_ne_zero hw)]; rfl
    · next hnw =>
      have hnil : List.finRange wf.weight = [] := by
        rw [List.eq_nil_iff_length_eq_zero, List.length_finRange]; omega
      rw [hnil]; rfl
  -- Using `h1`, `(append f₁ f₂)` has signed sum = `s₁ + s₂`, so `|s₁ + s₂| ≤ |s₁| + |s₂|`.
  have hsumApp : (if hw : 0 < (WinReductionFamily.append f₁ f₂).weight then
        ((WinReductionFamily.append f₁ f₂).weight : Rat) *
          signedAdvantage evalOp (((WinReductionFamily.append f₁ f₂).combine hw).applyToAdversary A) o₁ o₂
      else 0) =
      (if hw : 0 < f₁.weight then (f₁.weight : Rat) * signedAdvantage evalOp ((f₁.combine hw).applyToAdversary A) o₁ o₂ else 0) +
      (if hw : 0 < f₂.weight then (f₂.weight : Rat) * signedAdvantage evalOp ((f₂.combine hw).applyToAdversary A) o₁ o₂ else 0) := by
    rw [h1, h1, h1]
    dsimp only [WinReductionFamily.weight, WinReductionFamily.select]
    rw [sumRat_finRange_add f₁.weight f₂.weight]
    congr 1
    · apply sumRat_congr; intro i _
      simp only [i.isLt, ↓reduceDIte]
    · apply sumRat_congr; intro j _
      have hnlt : ¬ (f₁.weight + j.val < f₁.weight) := by omega
      simp only [hnlt, ↓reduceDIte]
      have heq : (⟨f₁.weight + j.val - f₁.weight, by omega⟩ : Fin f₂.weight) = j := Fin.ext (by dsimp; omega)
      rw [heq]
  have habs := congrArg Rat.abs hsumApp
  have htri := rat_abs_add_le
    (if hw : 0 < f₁.weight then (f₁.weight : Rat) * signedAdvantage evalOp ((f₁.combine hw).applyToAdversary A) o₁ o₂ else 0)
    (if hw : 0 < f₂.weight then (f₂.weight : Rat) * signedAdvantage evalOp ((f₂.combine hw).applyToAdversary A) o₁ o₂ else 0)
  have hcastAbs : ∀ (wf : WinReductionFamily Op O₁ O₂ Bool Out),
      (if hw : 0 < wf.weight then (wf.weight : Rat) * signedAdvantage evalOp ((wf.combine hw).applyToAdversary A) o₁ o₂ else 0).abs =
      (if hw : 0 < wf.weight then (wf.weight : Rat) * unsignedAdvantage evalOp ((wf.combine hw).applyToAdversary A) o₁ o₂ else 0) := by
    intro wf; split
    · exact rat_abs_mul_nonneg (rat_natCast_nonneg _) _
    · simp [Rat.abs]
  rw [hcastAbs (WinReductionFamily.append f₁ f₂)] at habs
  rw [hcastAbs f₁, hcastAbs f₂] at htri
  grind

/-- **Master Soundness Theorem for Winning Games (`computationalSoundness_win`)**:
For every `WinProof π` of `W` (when `hopInd` uses a signed `hbridge`, i.e., `winProbability W₁ - winProbability W₂ ≤ signedAdvantage ...`
or single-hop `hopInd`), we bound `winProbability A W` by the sum of compiled attack advantages plus `statLoss`.

Note: Because `WinProof.hopInd` bridges `winProbability W₁ - winProbability W₂` via `unsignedAdvantage` (whose sign is
unknown across multiple independent `hopInd` steps), we measure `indSum` per-branch via
`sumRat (finRange weight) (fun idx => unsignedAdvantage (select idx) ...)` — or equivalently, when
an assumption `j` is used at most once in `hopInd` (the standard case for e.g. `E_k ∘ H`),
the single combined reduction `(B.indReds j).combine` achieves the exact bound! -/
def WinReductionBundle.indBranchUnsignedSum {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx} {O : OracleSpec I} {Out : Type}
    (evalOp : OpEval Op) (B : WinReductionBundle Op IndAs WinAs O Out)
    (A : AdversaryComp Op O Out) : Rat :=
  sumRat (IndAs.indices.map fun j =>
    sumRat ((List.finRange (B.indReds j).weight).map fun idx =>
      unsignedAdvantage evalOp (((B.indReds j).select idx).applyToAdversary A) (IndAs.left j) (IndAs.right j)))

/-- Helper: split branch-wise unsigned sum over `WinReductionFamily.append`. -/
theorem winReductionFamily_append_branch_unsigned {OpI I₁ I₂ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {Out : Type}
    (evalOp : OpEval Op) (f₁ f₂ : WinReductionFamily Op O₁ O₂ Bool Out)
    (A : AdversaryComp Op O₂ Out) (o₁ o₂ : OracleImpl O₁) :
    sumRat ((List.finRange (WinReductionFamily.append f₁ f₂).weight).map fun idx =>
      unsignedAdvantage evalOp (((WinReductionFamily.append f₁ f₂).select idx).applyToAdversary A) o₁ o₂) =
    sumRat ((List.finRange f₁.weight).map fun idx =>
      unsignedAdvantage evalOp ((f₁.select idx).applyToAdversary A) o₁ o₂) +
    sumRat ((List.finRange f₂.weight).map fun idx =>
      unsignedAdvantage evalOp ((f₂.select idx).applyToAdversary A) o₁ o₂) := by
  dsimp only [WinReductionFamily.weight, WinReductionFamily.select]
  rw [sumRat_finRange_add f₁.weight f₂.weight]
  congr 1
  · apply sumRat_congr; intro i _
    simp only [i.isLt, ↓reduceDIte]
  · apply sumRat_congr; intro k _
    have hnlt : ¬ (f₁.weight + k.val < f₁.weight) := by omega
    simp only [hnlt, ↓reduceDIte]
    have heq : (⟨f₁.weight + k.val - f₁.weight, by omega⟩ : Fin f₂.weight) = k := Fin.ext (by dsimp; omega)
    rw [heq]

/-- Helper: bound `|reductionFamilyWeightedAdvantage rf (toDist.applyToAdversary A)|` by the branch-wise unsigned
sum of `rf.composeWin toDist`. -/
theorem reductionFamily_composeWin_branch_le {OpI I₁ I₂ I₃ : Type} {Op : OracleSpec OpI}
    {O₁ : OracleSpec I₁} {O₂ : OracleSpec I₂} {O₃ : OracleSpec I₃} {Out : Type}
    (evalOp : OpEval Op) (toDist : WinReduction Op O₂ O₃ Bool Out) (rf : ReductionFamily Op O₁ O₂)
    (A : AdversaryComp Op O₃ Out) (o₁ o₂ : OracleImpl O₁) :
    (reductionFamilyWeightedAdvantage evalOp rf (toDist.applyToAdversary A) o₁ o₂).abs ≤
    sumRat ((List.finRange (rf.composeWin toDist).weight).map fun idx =>
      unsignedAdvantage evalOp (((rf.composeWin toDist).select idx).applyToAdversary A) o₁ o₂) := by
  rw [reductionFamilyWeightedAdvantage_eq_sum]
  have htri := sumRat_abs_le (List.finRange rf.weight)
    (fun idx => signedAdvantage evalOp ((rf.select idx).applyToAdversary (toDist.applyToAdversary A)) o₁ o₂)
  have hf1 : sumRat ((List.finRange (rf.composeWin toDist).weight).map fun idx =>
        unsignedAdvantage evalOp (((rf.composeWin toDist).select idx).applyToAdversary A) o₁ o₂) =
      sumRat ((List.finRange rf.weight).map fun idx =>
        unsignedAdvantage evalOp ((rf.select idx).applyToAdversary (toDist.applyToAdversary A)) o₁ o₂) := by
    dsimp only [ReductionFamily.composeWin, WinReductionFamily.weight, WinReductionFamily.select]
    rw [ReductionFamily.sumRat_family rf.weight (fun _ => 1)
      (fun i _ => unsignedAdvantage evalOp (((WinReduction.ofOriented (rf.select i)).composeWin toDist).applyToAdversary A) o₁ o₂)]
    apply sumRat_congr; intro i _
    change sumRat [unsignedAdvantage evalOp (((WinReduction.ofOriented (rf.select i)).composeWin toDist).applyToAdversary A) o₁ o₂] = _
    simp only [sumRat_cons, sumRat_nil]
    have hz : ∀ x : Rat, x + 0 = x := fun x => by grind
    rw [hz, WinReduction.applyToAdversary_composeWin]
    have hof : (WinReduction.ofOriented (rf.select i)).applyToAdversary (toDist.applyToAdversary A) =
        (rf.select i).applyToAdversary (toDist.applyToAdversary A) := by
      unfold WinReduction.ofOriented WinReduction.applyToAdversary OrientedReduction.applyToAdversary
        OracleReduction.applyToAdversary
      simp only [Comp.map, Comp.bind_assoc, Comp.pure_bind]
    rw [hof]
  rw [hf1]
  exact htri

/-- **Soundness Theorem for `WinProof`**:
For every `π : WinProof evalOp IndAs WinAs q_b W` and every `q_b`-bounded adversary `A`:
`winProbability evalOp A W ≤ (compileWin π).indBranchUnsignedSum evalOp A + (compileWin π).winSum evalOp A + (compileWin π).statLoss`. -/
theorem computationalSoundness_win {OpI IIdx WIdx I : Type} {Op : OracleSpec OpI}
    {evalOp : OpEval Op} {IndAs : IndAssumptions IIdx} {WinAs : WinAssumptions WIdx}
    {q_b : ENat} {O : OracleSpec I} {Out : Type} {W : WinGame O Out}
    (π : WinProof evalOp IndAs WinAs q_b W) :
    ∀ (A : AdversaryComp Op O Out), AdversaryQueryLe q_b A →
      winProbability evalOp A W ≤
      (compileWin π).indBranchUnsignedSum evalOp A +
      (compileWin π).winSum evalOp A +
      (compileWin π).statLoss := by
  induction π with
  | ideal q W₀ δ hδ hBound =>
    intro A hA
    have hind : (compileWin (WinProof.ideal (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) q W₀ δ hδ hBound)).indBranchUnsignedSum evalOp A = 0 := by
      dsimp only [WinReductionBundle.indBranchUnsignedSum, compileWin, WinReductionFamily.weight]
      have hz : sumRat (IndAs.indices.map fun _ => sumRat ([] : List Rat)) = 0 := by
        rw [sumRat_map_const]; simp
      exact hz
    have hwin : (compileWin (WinProof.ideal (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) q W₀ δ hδ hBound)).winSum evalOp A = 0 := by
      dsimp only [WinReductionBundle.winSum, compileWin]
      have hz : sumRat (WinAs.indices.map fun ℓ =>
          winReductionFamilyWeightedProbability evalOp WinReductionFamily.empty A (WinAs.game ℓ)) =
          sumRat (WinAs.indices.map fun _ => (0 : Rat)) :=
        sumRat_congr _ _ _ (fun ℓ _ => winReductionFamilyWeightedProbability_empty evalOp A _)
      rw [hz, sumRat_map_const]; grind
    rw [hind, hwin]
    have h1 := hBound A hA
    change winProbability evalOp A W₀ ≤ 0 + 0 + δ
    grind
  | winAssumption ℓ q =>
    intro A _
    letI := WinAs.decEq
    have hind : (compileWin (WinProof.winAssumption (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) ℓ q)).indBranchUnsignedSum evalOp A = 0 := by
      dsimp only [WinReductionBundle.indBranchUnsignedSum, compileWin, WinReductionFamily.weight]
      have hz : sumRat (IndAs.indices.map fun _ => sumRat ([] : List Rat)) = 0 := by
        rw [sumRat_map_const]; simp
      exact hz
    have hwin : (compileWin (WinProof.winAssumption (evalOp := evalOp) (IndAs := IndAs) (WinAs := WinAs) ℓ q)).winSum evalOp A =
        winProbability evalOp A (WinAs.game ℓ) := by
      dsimp only [WinReductionBundle.winSum, compileWin]
      rw [sumRat_kronecker WinAs.indices WinAs.nodup ℓ (WinAs.complete ℓ)]
      · simp only [↓reduceDIte, winReductionFamilyWeightedProbability_single]
        unfold winProbability
        let idWin : WinReduction Op (WinAs.assumptions ℓ).O (WinAs.assumptions ℓ).O
            (WinAs.assumptions ℓ).Out (WinAs.assumptions ℓ).Out :=
          { red := OracleReduction.identity Op (WinAs.assumptions ℓ).O
            finalize := fun out _ => Comp.pure out }
        have heq : idWin.applyToAdversary A = A := by
          have hcore : ∀ (c : AdversaryComp Op (WinAs.assumptions ℓ).O (WinAs.assumptions ℓ).Out),
              OracleReduction.lowerState ((OracleReduction.identity Op (WinAs.assumptions ℓ).O).liftAdversary c) () =
              c.map (fun a => (a, ())) := by
            intro c
            induction c with
            | pure a => rfl
            | call q k ih =>
              cases q with
              | oracle q₁ =>
                change OracleReduction.lowerState ((Comp.call (ReductionEffect.oracle q₁) Comp.pure).bind fun resp =>
                  (OracleReduction.identity Op (WinAs.assumptions ℓ).O).liftAdversary (k resp)) () = _
                rw [Comp.call_bind]
                simp only [OracleReduction.lowerState, Comp.map_call]
                congr 1; funext r; exact ih r
              | rand rd => simp only [OracleReduction.liftAdversary, OracleReduction.lowerState, Comp.map_call]; congr 1; funext x; exact ih x
              | op p    => simp only [OracleReduction.liftAdversary, OracleReduction.lowerState, Comp.map_call]; congr 1; funext y; exact ih y
          unfold WinReduction.applyToAdversary OracleReduction.applyToAdversaryWithState
          change (OracleReduction.lowerState ((OracleReduction.identity Op (WinAs.assumptions ℓ).O).liftAdversary A) ()).bind
            (fun p => Comp.pure p.1) = A
          rw [hcore]
          exact (Comp.bind_assoc A (fun a => Comp.pure (a, ())) (fun p => Comp.pure p.1)).trans (Comp.bind_pure A)
        change Dist.probEvent (AdversaryComp.runWithState evalOp (idWin.applyToAdversary A) (WinAs.game ℓ).impl) _ = _
        rw [heq]
      · intro k hne
        simp only [hne, ↓reduceDIte, winReductionFamilyWeightedProbability_empty]
    rw [hind, hwin]
    change winProbability evalOp A (WinAs.game ℓ) ≤ 0 + winProbability evalOp A (WinAs.game ℓ) + 0
    grind
  | winReduction r q_out q_in W₁ W₂ hq hwin π ih =>
    intro A hA
    have h1 := hwin A hA
    have h2 := ih (r.applyToAdversary A) (hq A hA)
    have hind : (compileWin (WinProof.winReduction r q_out q_in W₁ W₂ hq hwin π)).indBranchUnsignedSum evalOp A =
        (compileWin π).indBranchUnsignedSum evalOp (r.applyToAdversary A) := by
      dsimp only [WinReductionBundle.indBranchUnsignedSum, compileWin]
      apply sumRat_congr; intro j _
      dsimp only [WinReductionFamily.composeWin, WinReductionFamily.weight, WinReductionFamily.select]
      rw [ReductionFamily.sumRat_family _ (fun _ => 1)
        (fun i _ => unsignedAdvantage evalOp ((((compileWin π).indReds j).select i |>.composeWin r).applyToAdversary A) (IndAs.left j) (IndAs.right j))]
      apply sumRat_congr; intro i _
      change sumRat [unsignedAdvantage evalOp ((((compileWin π).indReds j).select i |>.composeWin r).applyToAdversary A) (IndAs.left j) (IndAs.right j)] = _
      simp only [sumRat_cons, sumRat_nil]
      have hz : ∀ x : Rat, x + 0 = x := fun x => by grind
      rw [hz, WinReduction.applyToAdversary_composeWin]
    have hwinEq : (compileWin (WinProof.winReduction r q_out q_in W₁ W₂ hq hwin π)).winSum evalOp A =
        (compileWin π).winSum evalOp (r.applyToAdversary A) := by
      dsimp only [WinReductionBundle.winSum, compileWin]
      apply sumRat_congr; intro ℓ _
      exact winReductionFamily_composeWin_probability evalOp r _ A _
    rw [hind, hwinEq]
    change winProbability evalOp A W₂ ≤ _ + _ + (compileWin π).statLoss
    grind
  | hopInd q_b q_ind W₁ W₂ o₁ o₂ toDist hq hbridge πInd πWin ihWin =>
    intro A hA
    have hb := hbridge A hA
    have hindS := computationalSoundness_ind πInd (toDist.applyToAdversary A) (hq A hA)
    have hwinS := ihWin A hA
    have hwinEq : (compileWin (WinProof.hopInd q_b q_ind W₁ W₂ o₁ o₂ toDist hq hbridge πInd πWin)).winSum evalOp A =
        (compileInd πInd).winSum evalOp (toDist.applyToAdversary A) + (compileWin πWin).winSum evalOp A := by
      dsimp only [WinReductionBundle.winSum, IndReductionBundle.winSum, compileWin]
      rw [← sumRat_map_add]
      apply sumRat_congr; intro ℓ _
      rw [winReductionFamilyWeightedProbability_append, winReductionFamily_composeWin_probability]
    have hindLe : (compileInd πInd).indUnsignedSum evalOp (toDist.applyToAdversary A) +
        (compileWin πWin).indBranchUnsignedSum evalOp A ≤
        (compileWin (WinProof.hopInd q_b q_ind W₁ W₂ o₁ o₂ toDist hq hbridge πInd πWin)).indBranchUnsignedSum evalOp A := by
      dsimp only [IndReductionBundle.indUnsignedSum, WinReductionBundle.indBranchUnsignedSum, compileWin]
      rw [← sumRat_map_add]
      apply sumRat_le_sumRat
      intro j _
      rw [winReductionFamily_append_branch_unsigned]
      have hleft := reductionFamily_composeWin_branch_le evalOp toDist ((compileInd πInd).indReds j) A
        (IndAs.left j) (IndAs.right j)
      grind
    rw [hwinEq]
    change winProbability evalOp A W₁ ≤ _ + _ + ((compileInd πInd).statLoss + (compileWin πWin).statLoss)
    grind

end ConstructiveReductions
