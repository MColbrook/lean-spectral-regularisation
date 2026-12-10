module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionAllocatedEndpointWork
public import SpectralRegularisation.Implementation.RootSeedTriangularSubstitutionAlgebraWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

/-! The actual allocated S words satisfy the reviewed substitution algebra.
The mathematical unit proof is derived from the computed lower zeros and
diagonal ones, and supplies the physical inverse backend's input condition. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionAllocated
open DeterministicSpectralRegularisation NLAComplexSelectionMemory NLAMatrixMemoryRefinement
  NLARootSeedTriangularSubstitutionAlgebra
open scoped BigOperators

theorem Result.upper {initial final : MachineState} (h : Result initial final) :
    (readMatrix final.memory (final.indices 91082) (initial.indices 0)).IsUpperTriangular := by
  intro i j hji
  simpa only [readMatrix,NLAMatrixBlockGather.complexWord,word,Nat.mul_comm] using h.lower i j hji

theorem Result.one {initial final : MachineState} (h : Result initial final) :
    ∀ i,(readMatrix final.memory (final.indices 91082) (initial.indices 0)) i i=1 := by
  intro i
  simpa only [readMatrix,NLAMatrixBlockGather.complexWord,word,Nat.mul_comm] using h.diagonal i

theorem Result.isUnit {initial final : MachineState} (h : Result initial final) :
    IsUnit (readMatrix final.memory (final.indices 91082) (initial.indices 0)) :=
  substitution_isUnit _ h.upper h.one

theorem Result.determinant {initial final : MachineState} (h : Result initial final) :
    (readMatrix final.memory (final.indices 91082) (initial.indices 0)).det=1 :=
  substitution_det _ h.upper h.one

theorem Result.word_recurrence {initial final : MachineState} (h : Result initial final) :
    ∀ i j : Fin (initial.indices 0),i < j →
      (word initial.memory (initial.indices 91081) j.val-
        (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i)*
        (readMatrix final.memory (final.indices 91082) (initial.indices 0)) i j=
      ∑ k : Fin (initial.indices 0),if i < k then
        (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i k*
          (readMatrix final.memory (final.indices 91082) (initial.indices 0)) k j else 0 := by
  intro i j hij
  simpa only [readMatrix,NLAMatrixBlockGather.complexWord,word,Nat.mul_comm] using h.recurrence i j hij

theorem Result.eigenvectors {initial final : MachineState} (h : Result initial final)
    (hT : (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)).IsUpperTriangular)
    (hValues : ∀ i : Fin (initial.indices 0),word initial.memory (initial.indices 91081) i.val=
      (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i) :
    readMatrix initial.memory (initial.indices 91080) (initial.indices 0)*
        readMatrix final.memory (final.indices 91082) (initial.indices 0)=
      readMatrix final.memory (final.indices 91082) (initial.indices 0)*
        Matrix.diagonal (fun i : Fin (initial.indices 0)=>word initial.memory (initial.indices 91081) i.val) :=
  substitution_mul _ _ _ hT h.upper h.one hValues h.word_recurrence

theorem Result.diagonalization {initial final : MachineState} (h : Result initial final)
    (hT : (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)).IsUpperTriangular)
    (hValues : ∀ i : Fin (initial.indices 0),word initial.memory (initial.indices 91081) i.val=
      (readMatrix initial.memory (initial.indices 91080) (initial.indices 0)) i i) :
    let S:=readMatrix final.memory (final.indices 91082) (initial.indices 0)
    S*S⁻¹=1 ∧ S⁻¹*S=1 ∧
      readMatrix initial.memory (initial.indices 91080) (initial.indices 0)=
        S*Matrix.diagonal (fun i : Fin (initial.indices 0)=>word initial.memory (initial.indices 91081) i.val)*S⁻¹ :=
  substitution_diagonalization _ _ _ hT h.upper h.one hValues h.word_recurrence

end NLASeedTriangularSubstitutionAllocated
end
