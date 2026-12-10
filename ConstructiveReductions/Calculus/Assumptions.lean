import ConstructiveReductions.Semantics.UntilBad

/-!
# Assumption Suites (`IndAssumptions`, `WinAssumptions`)

Finite indexed collections of indistinguishability assumptions (`IndAssumptions`) and
search/winning-game assumptions (`WinAssumptions`), equipped with computable disjoint
union (`⊕`) and finite index enumeration (eliminating noncomputable `Set.Finite` / `Fintype`).
-/

namespace ConstructiveReductions

/-- A single indistinguishability assumption: an oracle interface and a pair of oracles. -/
structure SingleIndAssumption : Type 2 where
  {I : Type}
  {O : OracleSpec I}
  game : IndGame O

/-- A single winning-game assumption: an oracle interface, adversary output type, and winning game. -/
structure SingleWinAssumption : Type 2 where
  {I : Type}
  {O : OracleSpec I}
  {Out : Type}
  game : WinGame O Out

/-- Finite indexed family of indistinguishability assumptions. -/
structure IndAssumptions (Idx : Type) : Type 2 where
  /-- Decidable equality on assumption indices. -/
  [decEq : DecidableEq Idx]
  /-- Explicit finite list of all assumption indices. -/
  indices : List Idx
  /-- No duplicate entries in `indices`. -/
  nodup : indices.Nodup
  /-- Every index `i : Idx` appears in `indices`. -/
  complete : ∀ i : Idx, i ∈ indices
  /-- Map from each index `i` to its indistinguishability game. -/
  assumptions : Idx → SingleIndAssumption

/-- Finite indexed family of winning-game assumptions. -/
structure WinAssumptions (Idx : Type) : Type 2 where
  /-- Decidable equality on winning-assumption indices. -/
  [decEq : DecidableEq Idx]
  /-- Explicit finite list of all winning-assumption indices. -/
  indices : List Idx
  /-- No duplicate entries in `indices`. -/
  nodup : indices.Nodup
  /-- Every index `i : Idx` appears in `indices`. -/
  complete : ∀ i : Idx, i ∈ indices
  /-- Map from each index `i` to its winning game. -/
  assumptions : Idx → SingleWinAssumption

namespace IndAssumptions

/-- Empty indistinguishability assumption suite. -/
def empty : IndAssumptions Empty where
  indices := []
  nodup := List.nodup_nil
  complete e := Empty.elim e
  assumptions e := Empty.elim e

/-- Singleton indistinguishability assumption suite indexed by `Unit`. -/
def single {I : Type} {O : OracleSpec I} (o₁ o₂ : OracleImpl O) : IndAssumptions Unit where
  indices := [()]
  nodup := by simp
  complete u := by cases u; simp
  assumptions _ := { I := I, O := O, game := { left := o₁, right := o₂ } }

/-- Disjoint union of two indistinguishability assumption suites. -/
def oplus {AIdx BIdx : Type} (A : IndAssumptions AIdx) (B : IndAssumptions BIdx) :
    IndAssumptions (AIdx ⊕ BIdx) where
  decEq :=
    letI := A.decEq
    letI := B.decEq
    inferInstance
  indices := A.indices.map Sum.inl ++ B.indices.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact list_nodup_map (fun _ _ h => Sum.inl.inj h) A.nodup
    · exact list_nodup_map (fun _ _ h => Sum.inr.inj h) B.nodup
    · intro x hx y hy hEq
      subst hEq
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, h⟩
      cases h
  complete x := by
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, A.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, B.complete b, rfl⟩)
  assumptions
    | .inl a => A.assumptions a
    | .inr b => B.assumptions b

/-- Convenience accessor for the left oracle of assumption `j`. -/
abbrev left {Idx : Type} (A : IndAssumptions Idx) (j : Idx) : OracleImpl (A.assumptions j).O :=
  (A.assumptions j).game.left

/-- Convenience accessor for the right oracle of assumption `j`. -/
abbrev right {Idx : Type} (A : IndAssumptions Idx) (j : Idx) : OracleImpl (A.assumptions j).O :=
  (A.assumptions j).game.right

end IndAssumptions

namespace WinAssumptions

/-- Empty winning-game assumption suite. -/
def empty : WinAssumptions Empty where
  indices := []
  nodup := List.nodup_nil
  complete e := Empty.elim e
  assumptions e := Empty.elim e

/-- Singleton winning-game assumption suite indexed by `Unit`. -/
def single {I : Type} {O : OracleSpec I} {Out : Type} (W : WinGame O Out) : WinAssumptions Unit where
  indices := [()]
  nodup := by simp
  complete u := by cases u; simp
  assumptions _ := { I := I, O := O, Out := Out, game := W }

/-- Disjoint union of two winning-game assumption suites. -/
def oplus {AIdx BIdx : Type} (A : WinAssumptions AIdx) (B : WinAssumptions BIdx) :
    WinAssumptions (AIdx ⊕ BIdx) where
  decEq :=
    letI := A.decEq
    letI := B.decEq
    inferInstance
  indices := A.indices.map Sum.inl ++ B.indices.map Sum.inr
  nodup := by
    refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
    · exact list_nodup_map (fun _ _ h => Sum.inl.inj h) A.nodup
    · exact list_nodup_map (fun _ _ h => Sum.inr.inj h) B.nodup
    · intro x hx y hy hEq
      subst hEq
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      rcases List.mem_map.mp hy with ⟨b, _, h⟩
      cases h
  complete x := by
    cases x with
    | inl a => exact List.mem_append_left _ (List.mem_map.mpr ⟨a, A.complete a, rfl⟩)
    | inr b => exact List.mem_append_right _ (List.mem_map.mpr ⟨b, B.complete b, rfl⟩)
  assumptions
    | .inl a => A.assumptions a
    | .inr b => B.assumptions b

/-- Convenience accessor for winning game `ℓ`. -/
abbrev game {Idx : Type} (W : WinAssumptions Idx) (ℓ : Idx) :
    WinGame (W.assumptions ℓ).O (W.assumptions ℓ).Out :=
  (W.assumptions ℓ).game

end WinAssumptions

infixl:65 " ⊕ᵢ " => IndAssumptions.oplus
infixl:65 " ⊕ᵥ " => WinAssumptions.oplus

end ConstructiveReductions
