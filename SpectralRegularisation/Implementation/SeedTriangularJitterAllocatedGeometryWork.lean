module

public import SpectralRegularisation.Implementation.SeedTriangularJitterAllocatedEndpointWork

@[expose] public section

/-! Geometry of the actually allocated second shift. The original delta
is read from REAL90000; the diagonal values are actual stored complex words. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterAllocated
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAComplexSelectionMemory
  NLARootSeedDiagonalShift NLARootSeedOrderedShift
open scoped Matrix.Norms.L2Operator BigOperators

theorem Result.step_positive {initial final : MachineState} (h : Result initial final)
    (hn : 0 < initial.indices 0) (hd : 0 < initial.registers 90000) : 0 < final.registers 190 := by
  rw [h.step]
  have hnreal : 0 < (initial.indices 0:ℝ) := by exact_mod_cast hn
  exact div_pos hd (by positivity)

theorem Result.operator_displacement {initial final : MachineState} (h : Result initial final)
    (hn : 0 < initial.indices 0) (hd : 0 ≤ initial.registers 90000) :
    ‖readMatrix final.memory (final.indices 91080) (initial.indices 0)-
      readMatrix initial.memory (initial.indices 91065) (initial.indices 0)‖ ≤ initial.registers 90000/8 := by
  rw [h.matrix]
  simpa [shiftedTriangular] using shiftDiagonal_delta_bound (initial.indices 0) hn (initial.registers 90000) hd

theorem Result.upper {initial final : MachineState} (h : Result initial final)
    (hUpper : (readMatrix initial.memory (initial.indices 91065) (initial.indices 0)).IsUpperTriangular) :
    (readMatrix final.memory (final.indices 91080) (initial.indices 0)).IsUpperTriangular := by
  rw [h.matrix]
  exact shiftedTriangular_upper _ _ hUpper

theorem Result.nodes_shifted {initial final : MachineState} (h : Result initial final)
    (j : Fin (initial.indices 0)) :
    word final.memory (final.indices 91081) j.val=
      shiftedNodes (fun i=>readMatrix initial.memory (initial.indices 91065) (initial.indices 0) i i)
        (initial.registers 90000/(8*(initial.indices 0:ℝ))) j := by
  rw [h.nodes j,h.matrix,shiftedTriangular_diagonal]

theorem Result.charpoly {initial final : MachineState} (h : Result initial final)
    (hUpper : (readMatrix initial.memory (initial.indices 91065) (initial.indices 0)).IsUpperTriangular) :
    (readMatrix final.memory (final.indices 91080) (initial.indices 0)).charpoly=
      ∏ j : Fin (initial.indices 0),(Polynomial.X-Polynomial.C (word final.memory (final.indices 91081) j.val)) := by
  rw [h.matrix,shiftedTriangular_charpoly _ _ hUpper]
  apply Finset.prod_congr rfl
  intro j hj
  rw [←h.nodes_shifted j]

theorem Result.gap {initial final : MachineState} (h : Result initial final)
    (hd : 0 ≤ initial.registers 90000)
    (hOrder : Monotone (fun i : Fin (initial.indices 0)=>
      (readMatrix initial.memory (initial.indices 91065) (initial.indices 0) i i).re))
    (i j : Fin (initial.indices 0)) (hne : i≠j) :
    initial.registers 90000/(8*(initial.indices 0:ℝ)) ≤
      ‖word final.memory (final.indices 91081) i.val-word final.memory (final.indices 91081) j.val‖ := by
  rw [h.nodes_shifted i,h.nodes_shifted j]
  exact pairwise_norm_gap _ _ (div_nonneg hd (by positivity)) hOrder i j hne

theorem Result.nodes_injective {initial final : MachineState} (h : Result initial final)
    (hn : 0 < initial.indices 0) (hd : 0 < initial.registers 90000)
    (hOrder : Monotone (fun i : Fin (initial.indices 0)=>
      (readMatrix initial.memory (initial.indices 91065) (initial.indices 0) i i).re)) :
    Function.Injective (fun j : Fin (initial.indices 0)=>word final.memory (final.indices 91081) j.val) := by
  intro i j he
  by_contra hne
  have hg:=h.gap hd.le hOrder i j hne
  change word final.memory (final.indices 91081) i.val=word final.memory (final.indices 91081) j.val at he
  rw [he,sub_self,norm_zero] at hg
  have hp:=h.step_positive hn hd
  rw [h.step] at hp
  exact (not_le_of_gt hp) hg

theorem Result.denominator_ne_zero {initial final : MachineState} (h : Result initial final)
    (hn : 0 < initial.indices 0) (hd : 0 < initial.registers 90000)
    (hOrder : Monotone (fun i : Fin (initial.indices 0)=>
      (readMatrix initial.memory (initial.indices 91065) (initial.indices 0) i i).re))
    (i j : Fin (initial.indices 0)) (hne : i≠j) :
    word final.memory (final.indices 91081) j.val-
      readMatrix final.memory (final.indices 91080) (initial.indices 0) i i≠0 := by
  rw [←h.nodes i]
  intro he
  have hji:=(h.nodes_injective hn hd hOrder) (sub_eq_zero.mp he)
  exact hne hji.symm

end NLASeedTriangularJitterAllocated
end
