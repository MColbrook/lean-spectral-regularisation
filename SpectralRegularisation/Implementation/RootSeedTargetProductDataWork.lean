module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDataWork
public import SpectralRegularisation.Implementation.RootSeedTargetProductExecutionWork
public import SpectralRegularisation.Implementation.RootSeedSortedCoefficientErrorWork

@[expose] public section

/-! Meaning and persistent coefficient data across the actual allocated sorter
and target-product producer. Finite product views reuse the pinned Mathlib
identity. No target coefficients or future execution are supplied here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetProductData
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine
  NLARootSeedTargetProductProgram
open scoped BigOperators

theorem targetPolynomial_fin (initial : MachineState) :
    targetPolynomial initial = ∏ j : Fin (initial.indices 0),
      (X-C (readComplex initial.memory (initial.indices 91051) j)) := by
  unfold targetPolynomial NLAPolynomialProductTreeProduct.pointProduct
  exact (Fin.prod_univ_eq_prod_range
    (fun j => X-C (readComplex initial.memory (initial.indices 91051) j)) _).symm

theorem frontier_mono {initial final : MachineState}
    (h : NLARootSeedTargetProductExecution.Result initial final) :
    initial.indices 31 ≤ final.indices 31 := by
  rw [h.frontier]
  exact Nat.le_add_right _ _

theorem memory_prefix {initial final : MachineState}
    (h : NLARootSeedTargetProductExecution.Result initial final) :
    ∀ a,a < initial.indices 31 → final.memory a=initial.memory a := by
  intro a ha
  exact h.memory_frame a (Or.inl ha)

theorem coefficient_data_preserved {initial final : MachineState}
    (hData : CoefficientData initial)
    (h : NLARootSeedTargetProductExecution.Result initial final) : CoefficientData final := by
  exact hData.prefix_transfer h.dimension
    (h.metadata 16 (by decide) (by decide)) (h.metadata 26 (by decide) (by decide))
    (h.metadata 29 (by decide) (by decide)) (h.metadata 30 (by decide) (by decide))
    (frontier_mono h) (memory_prefix h)

theorem allocated_coefficient_data_preserved {initial final : MachineState}
    (hData : CoefficientData initial)
    (h : NLAComplexSortShiftAllocated.Result initial final) : CoefficientData final := by
  exact hData.prefix_transfer h.dimension
    (h.metadata 16 (by decide) (by decide) (by decide) (by decide))
    (h.metadata 26 (by decide) (by decide) (by decide) (by decide))
    (h.metadata 29 (by decide) (by decide) (by decide) (by decide))
    (h.metadata 30 (by decide) (by decide) (by decide) (by decide))
    h.frontier_mono h.prefix

theorem allocated_target_error {initial final : MachineState}
    (h : NLAComplexSortShiftAllocated.Result initial final) (hs : 0 ≤ initial.registers 190)
    (hR : ∀ j : Fin (initial.indices 0),
      ‖NLAComplexSelectionMemory.word initial.memory (initial.indices 91051) j‖ ≤ 5/2)
    (hsmall : (initial.indices 0:ℝ)*initial.registers 190 ≤ 1/2)
    (p : ℂ[X]) (error : ℝ)
    (hp : NLARootResidualCover.coefficientNorm (p-∏ j : Fin (initial.indices 0),
      (X-C (NLAComplexSelectionMemory.word initial.memory (initial.indices 91051) j))) ≤ error) :
    NLARootResidualCover.coefficientNorm (p-targetPolynomial final) ≤
      error+(initial.indices 0:ℝ)^2*initial.registers 190*(4:ℝ)^(initial.indices 0) := by
  rw [targetPolynomial_fin,h.dimension]
  exact NLARootSeedSortedCoefficientError.allocated_total_error h hs hR hsmall p error hp

end NLARootSeedTargetProductData
end
