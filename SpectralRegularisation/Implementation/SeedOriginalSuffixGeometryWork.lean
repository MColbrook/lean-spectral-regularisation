module

public import SpectralRegularisation.Implementation.SeedOriginalSuffixStateWork
public import SpectralRegularisation.Implementation.SeedOriginalSuffixMatricesWork

@[expose] public section

/-! Actual final unit-upper S, physical inverse and original value words.
All statements follow from internally constructed stage results. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedOriginalSuffix
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAComplexSelectionMemory
  NLASeedOriginalSuffixMatrices
open scoped BigOperators

theorem Result.upper {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    (readMatrix final.memory (final.indices 91082) (initial.indices 0)).IsUpperTriangular := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  rw [generated_basis hS hI hP]
  exact hS.upper

theorem Result.one {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    ∀ i,(readMatrix final.memory (final.indices 91082) (initial.indices 0)) i i=1 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  rw [generated_basis hS hI hP]
  exact hS.one

theorem Result.recurrence {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    ∀ i j : Fin (initial.indices 0),i < j →
      (word initial.memory (initial.indices 91081) j.val-
        (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i)*
        (readMatrix final.memory (final.indices 91082) (initial.indices 0)) i j=
      ∑ k : Fin (initial.indices 0),if i < k then
        (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i k*
          (readMatrix final.memory (final.indices 91082) (initial.indices 0)) k j else 0 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  rw [generated_basis hS hI hP]
  exact hS.word_recurrence

theorem Result.physical_inverses {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    readMatrix final.memory (final.indices 91083) (initial.indices 0)*
        readMatrix final.memory (final.indices 91082) (initial.indices 0)=1 ∧
      readMatrix final.memory (final.indices 91082) (initial.indices 0)*
        readMatrix final.memory (final.indices 91083) (initial.indices 0)=1 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  rw [final_basis hS hI hP,final_inverse hS hI hP]
  have hi:=hI.physical_inverses hS.basis_span
  rw [←NLASeedOriginalSuffixPair.dimension hS hI]
  exact hi

theorem Result.values {q R : ℕ} {initial final : MachineState} (h : Result q R initial final)
    (hSpan : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31)
    (j : Fin (initial.indices 0)) :
    word final.memory (final.indices 91081) j.val=word initial.memory (initial.indices 91081) j.val := by
  rw [h.high_indices 91081 (by decide) (Or.inl (by decide)) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)]
  apply Complex.ext
  · exact h.prefix _ (by have := j.is_lt;omega)
  · exact h.prefix _ (by have := j.is_lt;omega)

theorem Result.basis_pointer {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 91082=initial.indices 31 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  exact (product_high hP 91082 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)).trans
    (hI.basis_pointer.trans hS.basis_pointer)

theorem Result.inverse_pointer {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 91083=initial.indices 31+2*(initial.indices 0*initial.indices 0)+4 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  rw [product_high hP 91083 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide),
    hI.inverse_pointer,hS.frontier]

theorem Result.frontier {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 31=initial.indices 31+16*(initial.indices 0*initial.indices 0)+4+
      NLARootSeedInverseWorkspace.workspaceCoefficient q R*(initial.indices 0+1)^2 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  rw [hP.frontier,hI.frontier,hS.frontier,hI.dimension,hS.dimension]
  ring

theorem Result.basis_and_inverse_spans {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    final.indices 91082+2*(final.indices 0*final.indices 0) ≤ final.indices 31 ∧
      final.indices 91083+2*(final.indices 0*final.indices 0) ≤ final.indices 31 := by
  rw [h.basis_pointer,h.inverse_pointer,h.dimension,h.frontier]
  constructor <;> omega

theorem Result.product_spans {q R : ℕ} {initial final : MachineState} (h : Result q R initial final) :
    (∀ p,p=91084 ∨ p=91085 ∨ p=91086 →
      final.indices p+2*(final.indices 0*final.indices 0) ≤ final.indices 31) ∧
      final.indices 91087=final.indices 31 := by
  obtain ⟨s,inv,hS,hI,hP⟩:=h.stages
  constructor
  · intro p hp
    rcases hp with rfl|rfl|rfl
    · rw [hP.x_pointer,hP.dimension,hP.frontier];omega
    · rw [hP.y_pointer,hP.dimension,hP.frontier];omega
    · rw [hP.b_pointer,hP.dimension,hP.frontier];omega
  · exact hP.live_frontier.trans hP.frontier.symm

end NLASeedOriginalSuffix
end
