module

public import SpectralRegularisation.Implementation.RootSeedPolePrecisionHalfWork
public import SpectralRegularisation.Implementation.RootSeedPolePrecisionInverseWork
public import SpectralRegularisation.Implementation.RootSeedRowStoredErrorWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedRowUpdateMachine
open DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSeedKrylovWordBridge
open NLARootSeedPolePrecision NLARootSeedCoefficientMatrix NLARootResidualCover
open scoped Matrix.Norms.L2Operator

theorem clipped_inverse_from_cover {n : ℕ} (H : CMatrix n)
    (hH : NLARootSeedKrylov.upperHessenberg H) (hNorm : ‖H‖ ≤ (100:ℝ)/99)
    (L : ℕ) (delta : ℝ) (hn : 2 ≤ n) (hd : 0 < delta) (hSmall : delta ≤ 1)
    (hCover : 64*(n:ℝ)/delta ≤ (2:ℝ)^L) :
    ‖(candidateCoefficientMatrix (NLARootSeedClipping.clippedH H (delta/128)))⁻¹‖ ≤
      (2:ℝ)^(17*n*n*(L+1)) := by
  exact clipped_inverse_le_two_pow H hH hNorm (delta/128) (by positivity) (by nlinarith)
    L (eta_lower_bound n L delta hn hd hCover)

theorem Output.error_le_delta {initial final : MachineState} (h : Output initial final)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j, j ≤ initial.indices 0 →
      readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (L : ℕ) (delta : ℝ) (hd : 0 < delta)
    (hCover : 64*(initial.indices 0:ℝ)/delta ≤ (2:ℝ)^L)
    (hInv : ‖(candidateCoefficientMatrix (matrixWords (initial.indices 0) (initial.indices 16) initial.memory))⁻¹‖ ≤ (2:ℝ)^(17*initial.indices 0*initial.indices 0*(L+1)))
    (hError : coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) ≤ (1/2:ℝ)^(18*initial.indices 0*initial.indices 0*(L+1))) :
    ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ delta/8 := by
  have hNN : 0 ≤ coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) := by
    unfold coefficientNorm
    positivity
  calc
    _ ≤ ‖(candidateCoefficientMatrix (matrixWords (initial.indices 0) (initial.indices 16) initial.memory))⁻¹‖*
        coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) := h.error_bound hData target hF
    _ ≤ (2:ℝ)^(17*initial.indices 0*initial.indices 0*(L+1))*(1/2:ℝ)^(18*initial.indices 0*initial.indices 0*(L+1)) :=
      mul_le_mul hInv hError hNN (by positivity)
    _ ≤ delta/8 := inverse_threshold_budget _ L delta hData.dimension hd hCover

theorem Output.clipped_error_le_delta {initial final : MachineState} (h : Output initial final)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j, j ≤ initial.indices 0 →
      readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (H : CMatrix (initial.indices 0)) (hH : NLARootSeedKrylov.upperHessenberg H)
    (hNorm : ‖H‖ ≤ (100:ℝ)/99) (L : ℕ) (delta : ℝ)
    (hd : 0 < delta) (hSmall : delta ≤ 1)
    (hCover : 64*(initial.indices 0:ℝ)/delta ≤ (2:ℝ)^L)
    (hStored : matrixWords (initial.indices 0) (initial.indices 16) initial.memory=NLARootSeedClipping.clippedH H (delta/128))
    (hError : coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) ≤ (1/2:ℝ)^(18*initial.indices 0*initial.indices 0*(L+1))) :
    ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ delta/8 := by
  have hi := clipped_inverse_from_cover H hH hNorm L delta hData.dimension hd hSmall hCover
  rw [←hStored] at hi
  exact h.error_le_delta hData target hF L delta hd hCover hi hError

theorem rowUpdateProgram_controlled (initial : MachineState) (hp : initial.pc=0)
    (hData : CoefficientData initial) (target : Polynomial ℂ)
    (hF : ∀ j, j ≤ initial.indices 0 →
      readComplex initial.memory (initial.indices 91050) j=target.coeff j)
    (hMonic : target.Monic) (hDegree : target.natDegree=initial.indices 0)
    (H : CMatrix (initial.indices 0)) (hH : NLARootSeedKrylov.upperHessenberg H)
    (hNorm : ‖H‖ ≤ (100:ℝ)/99) (L : ℕ) (delta : ℝ)
    (hd : 0 < delta) (hSmall : delta ≤ 1)
    (hCover : 64*(initial.indices 0:ℝ)/delta ≤ (2:ℝ)^L)
    (hStored : matrixWords (initial.indices 0) (initial.indices 16) initial.memory=NLARootSeedClipping.clippedH H (delta/128))
    (hErrorParts : coefficientNorm ((matrixWords (initial.indices 0) (initial.indices 16) initial.memory).charpoly-target) ≤
      ((initial.indices 0+1:ℕ):ℝ)*(2:ℝ)^(initial.indices 0)*
          (1/2:ℝ)^((256*initial.indices 0*(L+1))^8)+
        (initial.indices 0:ℝ)^2*(1/2:ℝ)^(64*initial.indices 0*initial.indices 0*(L+1))*
          (4:ℝ)^(initial.indices 0)) :
    ∃ ticks final, execute rowUpdateProgram ticks initial=some final ∧ Halted rowUpdateProgram final ∧
      ticks ≤ 500*(initial.indices 0+1)^2 ∧ Output initial final ∧ CoefficientData final ∧
      (matrixWords (initial.indices 0) (final.indices 34) final.memory).charpoly=target ∧
      ‖matrixWords (initial.indices 0) (final.indices 34) final.memory-matrixWords (initial.indices 0) (initial.indices 16) initial.memory‖ ≤ delta/8 := by
  have hError := hErrorParts.trans (combined_coefficient_error_bound _ L hData.dimension)
  obtain ⟨ticks,final,he,hh,ht,ho,hdOut,hChar⟩ :=
    rowUpdateProgram_charpoly initial hp hData target hF hMonic hDegree
  exact ⟨ticks,final,he,hh,ht,ho,hdOut,hChar,
    ho.clipped_error_le_delta hData target hF H hH hNorm L delta hd hSmall hCover hStored hError⟩

end NLARootSeedRowUpdateMachine
end
