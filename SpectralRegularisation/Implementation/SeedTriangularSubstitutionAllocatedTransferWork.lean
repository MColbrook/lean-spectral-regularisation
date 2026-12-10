module

public import SpectralRegularisation.Implementation.SeedTriangularSubstitutionAllocatedMeaningWork
public import SpectralRegularisation.Implementation.SeedEigenvectorDirectMeaningWork

@[expose] public section

/-! Ordinary matrix and value words remain available across every subsequent
prefix-preserving allocation. The actual S unit condition has been proved. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularSubstitutionAllocated
open DeterministicSpectralRegularisation NLAComplexSelectionMemory NLAMatrixMemoryRefinement

theorem Result.current_unit {initial final : MachineState} (h : Result initial final) :
    IsUnit (readMatrix final.memory (final.indices 91082) (final.indices 0)) := by
  rw [h.dimension]
  exact h.isUnit

theorem Result.source_matrices_preserved {initial final : MachineState} (h : Result initial final)
    (hT : initial.indices 91080+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31) :
    readMatrix final.memory (initial.indices 91080) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91080) (initial.indices 0) :=
  NLASeedEigenvectorDirectMeaning.matrix_prefix _ _ _ _ _ hT h.prefix

theorem Result.source_values_preserved {initial final : MachineState} (h : Result initial final)
    (hV : initial.indices 91081+2*initial.indices 0 ≤ initial.indices 31) (j : Fin (initial.indices 0)) :
    word final.memory (initial.indices 91081) j.val=word initial.memory (initial.indices 91081) j.val := by
  apply Complex.ext
  · exact h.prefix _ (by have := j.is_lt;omega)
  · exact h.prefix _ (by have := j.is_lt;omega)

end NLASeedTriangularSubstitutionAllocated
end
