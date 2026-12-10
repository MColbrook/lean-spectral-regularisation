module

public import SpectralRegularisation.Implementation.ComplexSortShiftAllocatedExecutionWork
public import SpectralRegularisation.Implementation.ComplexShiftBoundsWork

@[expose] public section

/-! Geometric and polynomial consequences of the actual complex-pair
permutation and additive shift. Imported ordered-shift proofs are reused
with attribution; their six existing claims receive zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShiftAllocated
open DeterministicSpectralRegularisation NLAComplexSelectionMemory
  NLARootSeedOrderedShift NLAComplexShiftBounds Polynomial
open scoped BigOperators

theorem Result.sorted_norm_bound {initial final : MachineState} (h : Result initial final)
    (R : ℝ) (hR : ∀ j : Fin (initial.indices 0),
      ‖word initial.memory (initial.indices 91051) j‖≤R) :
    ∀ j : Fin (initial.indices 0),‖word final.memory (initial.indices 31) j‖≤R := by
  obtain ⟨σ,hσ⟩:=h.permutation
  intro j
  rw [hσ j]
  exact hR (σ j)

theorem Result.shifted_function {initial final : MachineState} (h : Result initial final) :
    (fun j : Fin (initial.indices 0)=>word final.memory (initial.indices 31+2*initial.indices 0) j)=
      shiftedNodes (fun j=>word final.memory (initial.indices 31) j) (initial.registers 190) := by
  funext j
  exact h.shifted_words j j.isLt

theorem Result.shifted_injective {initial final : MachineState} (h : Result initial final)
    (hs : 0 < initial.registers 190) :
    Function.Injective (fun j : Fin (initial.indices 0)=>
      word final.memory (initial.indices 31+2*initial.indices 0) j) := by
  rw [h.shifted_function]
  exact shiftedNodes_injective _ _ hs h.ordered

theorem Result.pairwise_gap {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190) (i j : Fin (initial.indices 0)) (hne : i≠j) :
    initial.registers 190 ≤ ‖word final.memory (initial.indices 31+2*initial.indices 0) i-
      word final.memory (initial.indices 31+2*initial.indices 0) j‖ := by
  rw [congrFun h.shifted_function i,congrFun h.shifted_function j]
  exact pairwise_norm_gap _ _ hs h.ordered i j hne

theorem Result.norm_shifted_le {initial final : MachineState} (h : Result initial final)
    (R : ℝ) (hs : 0 ≤ initial.registers 190)
    (hR : ∀ j : Fin (initial.indices 0),
      ‖word initial.memory (initial.indices 91051) j‖≤R) (j : Fin (initial.indices 0)) :
    ‖word final.memory (initial.indices 31+2*initial.indices 0) j‖≤R+(initial.indices 0:ℝ)*initial.registers 190 := by
  rw [congrFun h.shifted_function j]
  exact NLAComplexShiftBounds.norm_shifted_le _ _ R hs (h.sorted_norm_bound R hR) j

theorem Result.norm_shifted_le_three {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190)
    (hR : ∀ j : Fin (initial.indices 0),
      ‖word initial.memory (initial.indices 91051) j‖≤5/2)
    (hsmall : (initial.indices 0:ℝ)*initial.registers 190≤1/2)
    (j : Fin (initial.indices 0)) :
    ‖word final.memory (initial.indices 31+2*initial.indices 0) j‖≤3 := by
  have hb:=h.norm_shifted_le (5/2) hs hR j
  linarith

theorem Result.displacement {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190) (j : Fin (initial.indices 0)) :
    ‖word final.memory (initial.indices 31+2*initial.indices 0) j-word final.memory (initial.indices 31) j‖=
      (j.val:ℝ)*initial.registers 190 := by
  rw [congrFun h.shifted_function j]
  exact norm_shifted_sub _ _ hs j

theorem Result.factor_product_unchanged {initial final : MachineState} (h : Result initial final) :
    (∏ j : Fin (initial.indices 0),(X-C (word final.memory (initial.indices 31) j)))=
      ∏ j : Fin (initial.indices 0),(X-C (word initial.memory (initial.indices 91051) j)) := by
  obtain ⟨σ,hσ⟩:=h.permutation
  calc
    _ = ∏ j : Fin (initial.indices 0),
        (X-C (word initial.memory (initial.indices 91051) (σ j))) := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [hσ j]
    _ = _ := Equiv.prod_comp σ (fun j=>X-C (word initial.memory (initial.indices 91051) j))

theorem Result.actual_nodes_word {initial final : MachineState} (h : Result initial final)
    (j : Fin (initial.indices 0)) :
    word final.memory (final.indices 91051) j=
      shiftedNodes (fun i=>word final.memory (initial.indices 31) i) (initial.registers 190) j := by
  rw [h.nodes]
  exact congrFun h.shifted_function j

theorem Result.actual_nodes_injective {initial final : MachineState} (h : Result initial final)
    (hs : 0 < initial.registers 190) :
    Function.Injective (fun j : Fin (initial.indices 0)=>word final.memory (final.indices 91051) j) := by
  rw [h.nodes]
  exact h.shifted_injective hs

theorem Result.actual_nodes_gap {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190) (i j : Fin (initial.indices 0)) (hne : i≠j) :
    initial.registers 190 ≤ ‖word final.memory (final.indices 91051) i-
      word final.memory (final.indices 91051) j‖ := by
  rw [h.nodes]
  exact h.pairwise_gap hs i j hne

theorem Result.actual_nodes_norm {initial final : MachineState} (h : Result initial final)
    (hs : 0 ≤ initial.registers 190)
    (hR : ∀ j : Fin (initial.indices 0),‖word initial.memory (initial.indices 91051) j‖≤5/2)
    (hsmall : (initial.indices 0:ℝ)*initial.registers 190≤1/2) (j : Fin (initial.indices 0)) :
    ‖word final.memory (final.indices 91051) j‖≤3 := by
  rw [h.nodes]
  exact h.norm_shifted_le_three hs hR hsmall j

end NLAComplexSortShiftAllocated
end
