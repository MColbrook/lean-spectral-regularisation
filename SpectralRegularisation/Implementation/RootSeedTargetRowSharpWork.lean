module

public import SpectralRegularisation.Implementation.RootSeedComputedTargetBudgetWork

@[expose] public section

/-! A sharper consequence of the existing computed precision. The original
delta/8 budget and every instruction are unchanged. Exact dyadic powers
leave enough margin to bound the actual row update by delta/512. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetRowSharp
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine NLARootResidualCover
  NLARootSeedCoefficientMatrix NLARootSeedPolePrecision NLARootSeedComputedTargetBudget
  NLARootSeedTargetProductProgram
open scoped Matrix.Norms.L2Operator

theorem inverse_threshold_budget_512 (n L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    (2:ℝ)^(17*n*n*(L+1))*(1/2:ℝ)^(18*n*n*(L+1)) ≤ delta/512 := by
  have hMargin := threshold_margin n L hn
  have hDyadic := scaled_half_power_le (17*n*n*(L+1)) (18*n*n*(L+1)) (L+2) (by omega)
  have hEta := eta_lower_bound n L delta hn hd hCover
  have hPower : (1/2:ℝ)^(L+2)=(1/2:ℝ)^L/4 := by rw [pow_add];norm_num;ring
  calc
    _ ≤ (1/2:ℝ)^(L+2) := hDyadic
    _=(1/2:ℝ)^L/4 := hPower
    _≤(delta/128)/4 := div_le_div_of_nonneg_right hEta (by norm_num)
    _=delta/512 := by ring

theorem output_error_512 {initial final : MachineState} (h : Output initial final)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j,j ≤ initial.indices 0 → readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (L : ℕ) (delta : ℝ) (hd : 0 < delta)
    (hCover : 64*(initial.indices 0:ℝ)/delta ≤ (2:ℝ)^L)
    (hInv : ‖(candidateCoefficientMatrix (matrixWords (initial.indices 0) (initial.indices 16) initial.memory))⁻¹‖ ≤
      (2:ℝ)^(17*initial.indices 0*initial.indices 0*(L+1)))
    (hError : coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) ≤
      (1/2:ℝ)^(18*initial.indices 0*initial.indices 0*(L+1))) :
    ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-
      matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ delta/512 := by
  have hNN : 0 ≤ coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) := by
    unfold coefficientNorm
    positivity
  exact (h.error_bound hData target hF).trans ((mul_le_mul hInv hError hNN (by positivity)).trans
    (inverse_threshold_budget_512 _ L delta hData.dimension hd hCover))

theorem computed_error_512 {source current final : MachineState} (hData : CoefficientData source)
    (h : NLARootSeedTargetPoleExecution.Result source current) (hRow : Output current final)
    (H : CMatrix (source.indices 0)) (hH : NLARootSeedKrylov.upperHessenberg H) (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords (source.indices 0) (source.indices 16) source.memory=
      NLARootSeedClipping.clippedH H (source.registers 89/128))
    (hd : 0 < source.registers 89) (hu : source.registers 89 ≤ 1) :
    ‖matrixWords (current.indices 0) (final.indices 34) final.memory-
      matrixWords (current.indices 0) (current.indices 16) current.memory‖ ≤ source.registers 89/512 := by
  obtain ⟨pre,hPre,hPreNorm,hPreStored⟩ := target_clipping_data hData h H hH hNorm hStored
  have hInverse := clipped_inverse_from_cover pre hPre hPreNorm (current.indices 91010)
    (source.registers 89) h.coefficient_data.dimension hd hu (target_cover h)
  rw [←hPreStored] at hInverse
  have hError := (target_error_parts h).trans
    (combined_coefficient_error_bound (current.indices 0) (current.indices 91010) h.coefficient_data.dimension)
  exact output_error_512 hRow h.coefficient_data (targetPolynomial current)
    (fun j hj => h.coefficients j (by rw [h.dimension] at hj;exact hj))
    (current.indices 91010) (source.registers 89) hd (target_cover h) hInverse hError

theorem assigned_matrix {initial final : MachineState} (h : Output initial final)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j,j ≤ initial.indices 0 → readComplex initial.memory (initial.indices 91050) j=target.coeff j) :
    matrixWords (initial.indices 0) (final.indices 34) final.memory=
      NLARootSeedPoleAssignment.assignedRowMatrix
        (matrixWords (initial.indices 0) (initial.indices 16) initial.memory)
        (lt_of_lt_of_le (by decide : 0 < 2) hData.dimension)
        (NLARootSeedRowInterpolation.correctionRow
          (matrixWords (initial.indices 0) (initial.indices 16) initial.memory) target) := by
  exact h.matrix_meaning _ target (lt_of_lt_of_le (by decide) hData.dimension) rfl
    (fun j hj => hData.meaning.1 j (le_of_lt hj)) (fun j hj => hF j (le_of_lt hj)) hData.meaning.2.2.2

theorem source_norm {source : MachineState} (H : CMatrix (source.indices 0)) (hNorm : ‖H‖ ≤ 100/99)
    (hStored : matrixWords (source.indices 0) (source.indices 16) source.memory=
      NLARootSeedClipping.clippedH H (source.registers 89/128))
    (hd : 0 < source.registers 89) (hu : source.registers 89 ≤ 1) :
    ‖matrixWords (source.indices 0) (source.indices 16) source.memory‖ ≤ 2 := by
  rw [hStored]
  exact (NLARootSeedClipping.clippedH_norm_lt_two H (source.registers 89/128)
    (by positivity) (by linarith) hNorm).le

end NLARootSeedTargetRowSharp
end
