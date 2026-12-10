module

/- Integer clocks for the executed reference value, interpolation and pencil
programs with fixed quotient-FFT polynomial clients. Degree enters linearly
in degreeWeight; its fifth ceiling-logarithm power remains explicit.
Determinant cubic width cost and the existing augmentation are retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceTableLogWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferencePencilLog
open NLAFFTClientReferenceScalarLog NLAFFTClientReferenceTableLog
open NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds

def interpolationConstant : ℕ :=
  ksMatrixConstant+256*NLAFFTClientScalarRuntimeLogBounds.interpolationConstant+128

def valuesBound (n k : ℕ) : ℕ :=
  ksMatrixConstant*(k+1)^2*degreeWeight n+240*(n+2)*(k+1)^3

def interpolationBound (n k : ℕ) : ℕ :=
  interpolationConstant*(k+1)^2*degreeWeight n+240*(n+2)*(k+1)^3

def pairConstant : ℕ := 2*interpolationConstant+2480

/- The unchanged determinant accounting is attributed to
NLAReferenceCauchyPencilValuesRuntime.extra_clock_bound. -/
theorem determinant_extra_clock_bound (n k : ℕ) :
    NLAReferenceCauchyPencilLayout.samples n*
      (NLAExactPivotDeterminantDraft.clock k+31)+39 ≤ 240*(n+2)*(k+1)^3 := by
  have hP : 1 ≤ (k+1)^3 := Nat.one_le_pow 3 _ (by omega)
  have hMul := Nat.mul_le_mul_left (n+1) hP
  unfold NLAReferenceCauchyPencilLayout.samples NLAExactPivotDeterminantDraft.clock
  nlinarith only [hP,hMul]

theorem values_clock_bound (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilValuesProgram.clock radix n k ≤ valuesBound n k := by
  have hm := ksMatrix_clock_bound radix n k
  have he := determinant_extra_clock_bound n k
  unfold NLAFFTClientReferenceCauchyPencilValuesProgram.clock valuesBound
  omega

theorem interpolation_polynomial_bound (radix n : ℕ) :
    NLAFFTClientPolynomialInterpolationExecution.interpolationClock radix
      (NLAReferenceCauchyPencilLayout.samples n) ≤
        (256*NLAFFTClientScalarRuntimeLogBounds.interpolationConstant)*degreeWeight n := by
  have hi := interpolation_bound radix (NLAReferenceCauchyPencilLayout.samples n)
  have hs := polylog_scaled (NLAReferenceCauchyPencilLayout.samples n+4) (n+2) 5
    (by unfold NLAReferenceCauchyPencilLayout.samples;omega)
  calc
    _ ≤ NLAFFTClientScalarRuntimeLogBounds.interpolationConstant*
        ((NLAReferenceCauchyPencilLayout.samples n+4)*
          (logSize (NLAReferenceCauchyPencilLayout.samples n+4))^5) := by
      simpa only [Nat.mul_assoc] using hi
    _ ≤ NLAFFTClientScalarRuntimeLogBounds.interpolationConstant*
        ((8*2^5)*(n+2)*(logSize (n+2))^5) := Nat.mul_le_mul_left _ hs
    _ = _ := by unfold degreeWeight;ring

theorem interpolation_clock_bound (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n k ≤
      interpolationBound n k := by
  have hv := values_clock_bound radix n k
  have hi := interpolation_polynomial_bound radix n
  have hd := degree_le_weight n
  have hFactor : 1 ≤ (k+1)^2 := Nat.one_le_pow 2 _ (by omega)
  have hW : degreeWeight n ≤ (k+1)^2*degreeWeight n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (degreeWeight n) hFactor
  have hiD : NLAFFTClientPolynomialInterpolationExecution.interpolationClock radix
      (NLAReferenceCauchyPencilLayout.samples n) ≤
        (256*NLAFFTClientScalarRuntimeLogBounds.interpolationConstant)*(k+1)^2*degreeWeight n := by
    apply hi.trans
    nlinarith only [Nat.mul_le_mul_left
      (256*NLAFFTClientScalarRuntimeLogBounds.interpolationConstant) hW]
  have he : 28*NLAReferenceCauchyPencilLayout.samples n+73 ≤ 128*(k+1)^2*degreeWeight n := by
    unfold NLAReferenceCauchyPencilLayout.samples
    nlinarith only [hd,hW,Nat.zero_le n]
  unfold NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock interpolationBound
    interpolationConstant valuesBound at *
  nlinarith only [hv,hiD,he]

theorem augmentation_clock_bound (n k : ℕ) :
    NLAReferenceCauchyPencilAugmentationProgram.clock n k ≤ 1000*(n+2)*(k+2)^2 := by
  unfold NLAReferenceCauchyPencilAugmentationProgram.clock NLAOrdinaryMatrixAppendLoop.matrixClock
  nlinarith [Nat.zero_le (n*k*k),Nat.zero_le (n*k),Nat.zero_le (k*k)]

theorem factor_square_le_cube (k : ℕ) :
    (k+1)^2 ≤ (k+2)^3 ∧ (k+2)^2 ≤ (k+2)^3 := by
  have h := Nat.pow_le_pow_right (by omega : 1 ≤ k+2) (by decide : 2 ≤ 3)
  exact ⟨(Nat.pow_le_pow_left (by omega : k+1 ≤ k+2) 2).trans h,h⟩

theorem interpolation_coarse_bound (radix n k j : ℕ) (hj : j ≤ k+1) :
    NLAFFTClientReferenceCauchyPencilInterpolationProgram.clock radix n j ≤
      (interpolationConstant+240)*(k+2)^3*degreeWeight n := by
  have h := interpolation_clock_bound radix n j
  have hpow : (j+1)^2 ≤ (k+2)^3 :=
    (Nat.pow_le_pow_left (by omega : j+1 ≤ k+2) 2).trans (factor_square_le_cube k).2
  have hcube : (j+1)^3 ≤ (k+2)^3 := Nat.pow_le_pow_left (by omega) 3
  have hd := degree_le_weight n
  have hFirst := Nat.mul_le_mul_left interpolationConstant
    (Nat.mul_le_mul_right (degreeWeight n) hpow)
  have hSecond := Nat.mul_le_mul_left 240 (Nat.mul_le_mul hd hcube)
  unfold interpolationBound at h
  nlinarith only [h,hFirst,hSecond]

theorem pair_clock_bound (radix n k : ℕ) :
    NLAFFTClientReferenceCauchyPencilPairProgram.clock radix n k ≤
      pairConstant*(k+2)^3*degreeWeight n := by
  have h1 := interpolation_coarse_bound radix n k k (by omega)
  have h2 := interpolation_coarse_bound radix n k (k+1) le_rfl
  have ha := augmentation_clock_bound n k
  have hd := degree_le_weight n
  have hp := (factor_square_le_cube k).2
  have haD : NLAReferenceCauchyPencilAugmentationProgram.clock n k ≤
      1000*(k+2)^3*degreeWeight n := by
    apply ha.trans
    nlinarith only [Nat.mul_le_mul_left 1000 (Nat.mul_le_mul hd hp)]
  have hF : 1 ≤ (k+2)^3 := Nat.one_le_pow 3 _ (by omega)
  have hW : degreeWeight n ≤ (k+2)^3*degreeWeight n := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (degreeWeight n) hF
  have he : 42*(n+1)+500 ≤ 1000*(k+2)^3*degreeWeight n := by
    nlinarith only [hd,hW,Nat.zero_le n]
  unfold NLAFFTClientReferenceCauchyPencilPairProgram.clock pairConstant
  nlinarith only [h1,h2,haD,he]

end NLAFFTClientReferencePencilLog
