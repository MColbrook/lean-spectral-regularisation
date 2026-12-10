module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectEndpointWork
public import SpectralRegularisation.Implementation.SeedDescendingVandermondeLinearIndependentWork

@[expose] public section

/-! Independence of the actual computed F columns. The two mathematical
premises refer only to the input R_H matrix and distinct input node words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorDirect
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLAComplexSelectionMemory NLASeedDescendingVandermondeLinearIndependent

theorem Result.output_isUnit {initial final : MachineState} (h : Result initial final)
    (hLeft : IsUnit (readMatrix initial.memory (initial.indices 29) (initial.indices 0)))
    (hDistinct : Function.Injective (fun j : Fin (initial.indices 0)=>
      word initial.memory (initial.indices 91051) j.val)) :
    IsUnit (readMatrix final.memory (final.indices 91060) (initial.indices 0)) := by
  rw [h.product]
  exact product_isUnit initial.memory (initial.indices 91051) (initial.indices 0) _ hLeft hDistinct

theorem Result.columns_linearIndependent {initial final : MachineState} (h : Result initial final)
    (hLeft : IsUnit (readMatrix initial.memory (initial.indices 29) (initial.indices 0)))
    (hDistinct : Function.Injective (fun j : Fin (initial.indices 0)=>
      word initial.memory (initial.indices 91051) j.val)) :
    LinearIndependent ℂ (fun j : Fin (initial.indices 0)=>fun i : Fin (initial.indices 0)=>
      readMatrix final.memory (final.indices 91060) (initial.indices 0) i j) :=
  Matrix.linearIndependent_cols_of_isUnit (h.output_isUnit hLeft hDistinct)

theorem Result.current_word_columns_linearIndependent {initial final : MachineState} (h : Result initial final)
    (hLeft : IsUnit (readMatrix initial.memory (initial.indices 29) (initial.indices 0)))
    (hDistinct : Function.Injective (fun j : Fin (initial.indices 0)=>
      word initial.memory (initial.indices 91051) j.val)) :
    LinearIndependent ℂ (fun j : Fin (final.indices 0)=>fun i : Fin (final.indices 0)=>
      word final.memory (final.indices 91060) (i.val*final.indices 0+j.val)) := by
  rw [h.dimension]
  simpa only [readMatrix,NLAMatrixBlockGather.complexWord,word,Nat.mul_comm] using
    h.columns_linearIndependent hLeft hDistinct

end NLASeedEigenvectorDirect
end
