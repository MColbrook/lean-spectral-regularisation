module

public import SpectralRegularisation.Implementation.RootSeedTargetPoleExecutionWork
public import SpectralRegularisation.Implementation.RootSeedAllocatedClippingDataWork
public import SpectralRegularisation.Implementation.RootSeedPolePrecisionBudgetWork

@[expose] public section

/-! The actual computed target discharges every coefficient-error premise
of the checked row-update budget. The dyadic cover comes from the computed
count's specification. Initial clipping data transfer through the proved
prefix, with no inverse, root, target-polynomial or numerical oracle. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedComputedTargetBudget
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootResidualCover
  NLARootSeedRootJitterProgram NLARootSeedTargetProductProgram
open scoped Matrix.Norms.L2Operator

theorem target_pc {source current : MachineState}
    (h : NLARootSeedTargetPoleExecution.Result source current) (pc : ℕ) :
    NLARootSeedTargetPoleExecution.Result source {current with pc:=pc} := by
  exact ⟨h.dimension,h.cachedDimension,h.level,h.precision,h.step,h.positive,h.metadata,
    h.savedDelta,h.frontier_mono,h.nodes_end,h.memory_prefix,
    NLARootSeedRootJitterExecution.coefficient_data_pc h.coefficient_data pc,
    h.charpoly,h.monic,h.degree,h.coefficients,h.node_norm,h.node_strictMono,
    h.node_injective,h.node_gap,h.coefficient_error⟩

theorem countLevel_cover (s : MachineState) :
    64*(s.indices 0:ℝ)/s.registers 89 ≤
      (2:ℝ)^NLARootSeedRealPrecisionExecution.countLevel s := by
  have h := NLARootRealDyadicCount.ceiling_spec (NLARootSeedRealPrecisionExecution.countInput s)
  simpa only [NLARootSeedRealPrecisionExecution.countLevel,
    NLARootSeedRealPrecisionExecution.countInput,mul_comm] using h

theorem target_cover {source current : MachineState}
    (h : NLARootSeedTargetPoleExecution.Result source current) :
    64*(current.indices 0:ℝ)/source.registers 89 ≤ (2:ℝ)^(current.indices 91010) := by
  rw [h.dimension,h.level]
  exact countLevel_cover source

theorem target_error_parts {source current : MachineState}
    (h : NLARootSeedTargetPoleExecution.Result source current) :
    coefficientNorm ((matrixWords (current.indices 0) (current.indices 16) current.memory).charpoly-
      targetPolynomial current) ≤
      ((current.indices 0+1:ℕ):ℝ)*(2:ℝ)^(current.indices 0)*
          (1/2:ℝ)^((256*current.indices 0*(current.indices 91010+1))^8)+
        (current.indices 0:ℝ)^2*(1/2:ℝ)^(64*current.indices 0*current.indices 0*(current.indices 91010+1))*
          (4:ℝ)^(current.indices 0) := by
  rw [h.charpoly,h.dimension,h.level]
  have hPref : (1:ℝ) ≤ ((source.indices 0+1:ℕ):ℝ) := by
    exact_mod_cast (show 1 ≤ source.indices 0+1 by omega)
  have hRoot : (2:ℝ)^(source.indices 0)*(1/2:ℝ)^precisionBits source ≤
      ((source.indices 0+1:ℕ):ℝ)*(2:ℝ)^(source.indices 0)*(1/2:ℝ)^precisionBits source := by
    have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPref (by positivity : 0 ≤ (2:ℝ)^(source.indices 0)))
      (by positivity : 0 ≤ (1/2:ℝ)^precisionBits source)
    simpa only [one_mul] using hh
  have hh := h.coefficient_error.trans (add_le_add hRoot (le_refl
    ((source.indices 0:ℝ)^2*(1/2:ℝ)^jitterExponent source*(4:ℝ)^(source.indices 0))))
  simpa only [precisionBits,NLARootSeedActualRootBounds.seedBits,jitterExponent,pow_two,Nat.mul_assoc] using hh

theorem target_clipping_data {source current : MachineState}
    (hData : CoefficientData source) (h : NLARootSeedTargetPoleExecution.Result source current)
    (H : CMatrix (source.indices 0)) (hH : NLARootSeedKrylov.upperHessenberg H)
    (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords (source.indices 0) (source.indices 16) source.memory=
      NLARootSeedClipping.clippedH H (source.registers 89/128)) :
    ∃ pre : CMatrix (current.indices 0),NLARootSeedKrylov.upperHessenberg pre ∧ ‖pre‖ ≤ 100/99 ∧
      matrixWords (current.indices 0) (current.indices 16) current.memory=
        NLARootSeedClipping.clippedH pre (source.registers 89/128) := by
  apply NLARootSeedAllocatedClippingData.resize_clipping_data (source.indices 0) (current.indices 0)
    (current.indices 16) h.dimension.symm current.memory H (source.registers 89/128) hH hNorm
  rw [h.metadata 16 (by decide) (by decide)]
  exact (NLARootSeedInverseMachine.matrix_below (source.indices 0) (source.indices 16)
    (source.indices 31) source current hData.h_end h.memory_prefix).trans hStored

theorem rowUpdate_from_computed_target {source current : MachineState}
    (hData : CoefficientData source) (h : NLARootSeedTargetPoleExecution.Result source current)
    (hp : current.pc=0) (H : CMatrix (source.indices 0))
    (hH : NLARootSeedKrylov.upperHessenberg H) (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords (source.indices 0) (source.indices 16) source.memory=
      NLARootSeedClipping.clippedH H (source.registers 89/128))
    (hd : 0 < source.registers 89) (hu : source.registers 89 ≤ 1) :
    ∃ ticks final,execute rowUpdateProgram ticks current=some final ∧ Halted rowUpdateProgram final ∧
      ticks ≤ 500*(current.indices 0+1)^2 ∧ Output current final ∧ CoefficientData final ∧
      (matrixWords (current.indices 0) (final.indices 34) final.memory).charpoly=targetPolynomial current ∧
      ‖matrixWords (current.indices 0) (final.indices 34) final.memory-
        matrixWords (current.indices 0) (current.indices 16) current.memory‖ ≤ source.registers 89/8 := by
  obtain ⟨pre,hPre,hPreNorm,hPreStored⟩ := target_clipping_data hData h H hH hNorm hStored
  apply rowUpdateProgram_controlled current hp h.coefficient_data (targetPolynomial current)
    (fun j hj => h.coefficients j (by rw [h.dimension] at hj; exact hj))
    h.monic (h.degree.trans h.dimension.symm) pre hPre hPreNorm
    (current.indices 91010) (source.registers 89) hd hu (target_cover h) hPreStored
  exact target_error_parts h

end NLARootSeedComputedTargetBudget
end
