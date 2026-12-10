module

public import SpectralRegularisation.Implementation.SeedTriangularJitterExecutionWork
public import SpectralRegularisation.Implementation.SeedTriangularJitterMeaningWork

@[expose] public section

/-! Actual matrix and spectral consequences of the checked diagonal loop.
Triangularity and real ordering are mathematical premises only where used. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitter
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLASeedTriangularJitterMeaning NLARootSeedDiagonalShift NLARootSeedOrderedShift
open scoped Matrix.Norms.L2Operator BigOperators

theorem Result.matrix {initial final : MachineState} (h : Result initial final) :
    readMatrix final.memory (initial.indices 100001) (initial.indices 100000)=
      shiftedTriangular (readMatrix initial.memory (initial.indices 100001) (initial.indices 100000))
        (initial.registers 190) := by
  rw [h.memory]
  exact shiftedMemory_matrix _ _ _ _

theorem Result.diagonal {initial final : MachineState} (h : Result initial final)
    (i : Fin (initial.indices 100000)) :
    readMatrix final.memory (initial.indices 100001) (initial.indices 100000) i i=
      readMatrix initial.memory (initial.indices 100001) (initial.indices 100000) i i+
        Complex.ofReal ((i.val:ℝ)*initial.registers 190) := by
  rw [h.matrix,shiftedTriangular_diagonal]
  rfl

theorem Result.operator_displacement {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190) :
    ‖readMatrix final.memory (initial.indices 100001) (initial.indices 100000)-
      readMatrix initial.memory (initial.indices 100001) (initial.indices 100000)‖ ≤
      (initial.indices 100000:ℝ)*initial.registers 190 := by
  rw [h.memory]
  exact shiftedMemory_norm_displacement _ _ _ _ hs

theorem Result.upper {initial final : MachineState} (h : Result initial final)
    (hUpper : (readMatrix initial.memory (initial.indices 100001) (initial.indices 100000)).IsUpperTriangular) :
    (readMatrix final.memory (initial.indices 100001) (initial.indices 100000)).IsUpperTriangular := by
  rw [h.matrix]
  exact shiftedTriangular_upper _ _ hUpper

theorem Result.charpoly {initial final : MachineState} (h : Result initial final)
    (hUpper : (readMatrix initial.memory (initial.indices 100001) (initial.indices 100000)).IsUpperTriangular) :
    (readMatrix final.memory (initial.indices 100001) (initial.indices 100000)).charpoly=
      ∏ i : Fin (initial.indices 100000),(Polynomial.X-Polynomial.C
        (shiftedNodes (fun j=>readMatrix initial.memory (initial.indices 100001) (initial.indices 100000) j j)
          (initial.registers 190) i)) := by
  rw [h.matrix]
  exact shiftedTriangular_charpoly _ _ hUpper

theorem Result.gap {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190)
    (hOrder : Monotone (fun i : Fin (initial.indices 100000)=>
      (readMatrix initial.memory (initial.indices 100001) (initial.indices 100000) i i).re))
    (i j : Fin (initial.indices 100000)) (hne : i≠j) :
    initial.registers 190 ≤ ‖readMatrix final.memory (initial.indices 100001) (initial.indices 100000) i i-
      readMatrix final.memory (initial.indices 100001) (initial.indices 100000) j j‖ := by
  rw [h.matrix,shiftedTriangular_diagonal,shiftedTriangular_diagonal]
  exact pairwise_norm_gap _ _ hs hOrder i j hne

end NLASeedTriangularJitter
end
