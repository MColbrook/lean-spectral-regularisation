module

/- Coefficient matrix cost for the actual quotient-FFT client port.
   The checked rational matrix scheme and its strict matrix exponent are
   reused from PolynomialMatrixPointRuntimeWork, with zero new credit for
   those results.  The coefficient count has a linear factor and a fifth
   power of the explicit ceiling-logarithm bound. -/
public import SpectralRegularisation.Implementation.FFTClientScalarRuntimeLogBoundsWork
public import SpectralRegularisation.Implementation.FFTClientPolynomialMatrixCoefficientExecutionWork
public import SpectralRegularisation.Implementation.PolynomialMatrixPointRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientCoefficientLogRuntime
open NLAFFTClientScalarLogBounds NLAFFTClientScalarRuntimeLogBounds
open NLAFFTClientPolynomialMatrixCoefficientData

def evaluationConstant : ℕ := 256*multipointConstant+114
def interpolationArrayConstant : ℕ := 256*interpolationConstant+169

theorem evaluation_array_bound (K k N : ℕ) :
    (k*k)*(NLAFFTClientPolynomialMultipointExecution.multipointClock K N (samples N)+19*samples N+34)+14 ≤
      evaluationConstant*(k*k+1)*(N+2)*(logSize (N+2))^5 := by
  let S := N+2
  let J := logSize S
  have hmp := multipoint_bound K N (samples N)
  have hscale := polylog_scaled (N+samples N+4) S 5 (by dsimp only [samples,S]; omega)
  have hmain : NLAFFTClientPolynomialMultipointExecution.multipointClock K N (samples N) ≤
      256*multipointConstant*S*J^5 := by
    apply hmp.trans
    calc
      _ = multipointConstant*((N+samples N+4)*(logSize (N+samples N+4))^5) := by ring
      _ ≤ multipointConstant*((8*2^5)*S*J^5) := Nat.mul_le_mul_left _ hscale
      _ = _ := by ring
  have hJ : 1 ≤ J^5 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge S)) 5
  have hS : 0 < S := by dsimp only [S]; omega
  have hSJ : S ≤ S*J^5 := by nlinarith only [hJ]
  have hone : 1 ≤ S*J^5 := by omega
  have hlinear : 19*samples N+34 ≤ 100*S*J^5 := by
    have he : 19*samples N+34 ≤ 100*S := by dsimp only [samples,S]; omega
    exact he.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 100 hSJ)
  have hrow : NLAFFTClientPolynomialMultipointExecution.multipointClock K N (samples N)+19*samples N+34 ≤
      (256*multipointConstant+100)*S*J^5 := by nlinarith only [hmain,hlinear]
  have htimes := Nat.mul_le_mul_left (k*k) hrow
  change _ ≤ evaluationConstant*(k*k+1)*S*J^5
  unfold evaluationConstant
  nlinarith only [htimes,hone,Nat.zero_le (multipointConstant*S*J^5)]

theorem interpolation_array_bound (K k N : ℕ) :
    (k*k)*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45)+19 ≤
      interpolationArrayConstant*(k*k+1)*(N+2)*(logSize (N+2))^5 := by
  let S := N+2
  let J := logSize S
  have hi := interpolation_bound K (samples N)
  have hscale := polylog_scaled (samples N+4) S 5 (by dsimp only [samples,S]; omega)
  have hmain : NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N) ≤
      256*interpolationConstant*S*J^5 := by
    apply hi.trans
    calc
      _ = interpolationConstant*((samples N+4)*(logSize (samples N+4))^5) := by ring
      _ ≤ interpolationConstant*((8*2^5)*S*J^5) := Nat.mul_le_mul_left _ hscale
      _ = _ := by ring
  have hJ : 1 ≤ J^5 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge S)) 5
  have hS : 0 < S := by dsimp only [S]; omega
  have hSJ : S ≤ S*J^5 := by nlinarith only [hJ]
  have hone : 1 ≤ S*J^5 := by omega
  have hlinear : 30*samples N+45 ≤ 150*S*J^5 := by
    have he : 30*samples N+45 ≤ 150*S := by dsimp only [samples,S]; omega
    exact he.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 150 hSJ)
  have hrow : NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45 ≤
      (256*interpolationConstant+150)*S*J^5 := by nlinarith only [hmain,hlinear]
  have htimes := Nat.mul_le_mul_left (k*k) hrow
  change _ ≤ interpolationArrayConstant*(k*k+1)*S*J^5
  unfold interpolationArrayConstant
  nlinarith only [htimes,hone,Nat.zero_le (interpolationConstant*S*J^5)]

theorem coefficient_clock_separated (q R : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ, 2 < ω ∧ ω < (119/50:ℝ) ∧ 0 < C ∧ ∀ K k N : ℕ,
      (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R k N:ℝ) ≤
        C*(logSize (N+2):ℝ)^5*
          (((k*k+1:ℕ):ℝ)*(N+2:ℕ)+(N+2:ℕ)*(max 1 k:ℕ)^ω) := by
  obtain ⟨ω,Cp,hω,hωp,hCp,hPoint⟩ :=
    NLAPolynomialMatrixPointRuntime.point_clock_bound q R (119/50) hq hRank hGap (by norm_num)
  let Ce : ℝ := (2*evaluationConstant+interpolationArrayConstant : ℕ)
  let Cs : ℝ := 2*Cp+60
  have hCe : 0 ≤ Ce := Nat.cast_nonneg _
  have hCs : 0 < Cs := by dsimp only [Cs]; linarith
  refine ⟨ω,Ce+Cs,hω,hωp,by linarith,?_⟩
  intro K k N
  let S := N+2
  let F : ℝ := (logSize S:ℝ)^5
  let U : ℝ := (max 1 k:ℕ)^ω
  have hU : 1 ≤ U := Real.one_le_rpow (by exact_mod_cast le_max_left 1 k) (by linarith)
  have hF : 1 ≤ F := by
    change (1:ℝ) ≤ (logSize S:ℝ)^5
    have h := Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge S)) 5
    simp only [one_pow] at h
    exact_mod_cast h
  have hS : (1:ℝ) ≤ S := by dsimp only [S]; exact_mod_cast (by omega : 1 ≤ N+2)
  have he := evaluation_array_bound K k N
  have hi := interpolation_array_bound K k N
  have hArrays :
      ((2*((k*k)*(NLAFFTClientPolynomialMultipointExecution.multipointClock K N (samples N)+19*samples N+34)+14)+
        ((k*k)*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45)+19):ℕ):ℝ) ≤
      Ce*((k*k+1:ℕ):ℝ)*(S:ℝ)*F := by
    dsimp only [Ce,F,S]
    exact_mod_cast (show 2*((k*k)*(NLAFFTClientPolynomialMultipointExecution.multipointClock K N (samples N)+19*samples N+34)+14)+
        ((k*k)*(NLAFFTClientPolynomialInterpolationExecution.interpolationClock K (samples N)+30*samples N+45)+19) ≤
      (2*evaluationConstant+interpolationArrayConstant)*(k*k+1)*(N+2)*(logSize (N+2))^5 by
        nlinarith only [he,hi])
  have hcount : (samples N:ℝ)+1 ≤ 2*(S:ℝ) := by dsimp only [samples,S]; push_cast; linarith
  have hpoint := hPoint k (samples N)
  have hpointBound : ((samples N*(NLAUniformMatrixRoot.rootClock q R k+22*(k*k)+39)+21:ℕ):ℝ) ≤
      2*Cp*(S:ℝ)*U := by
    apply hpoint.trans
    change Cp*((samples N:ℝ)+1)*U ≤ _
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcount hCp.le)
      (show 0 ≤ U by linarith)]
  have hconstant : (60:ℝ) ≤ 60*(S:ℝ)*U := by nlinarith only [mul_le_mul hS hU (by norm_num : (0:ℝ) ≤ 1) (by linarith : (0:ℝ) ≤ S)]
  have htotal : (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R k N:ℝ) ≤
      Ce*F*(((k*k+1:ℕ):ℝ)*(S:ℝ))+Cs*((S:ℝ)*U) := by
    simp only [NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at *
    dsimp only [Cs]
    nlinarith only [hArrays,hpointBound,hconstant]
  have hfirst : Ce*F*(((k*k+1:ℕ):ℝ)*(S:ℝ)) ≤
      (Ce+Cs)*F*(((k*k+1:ℕ):ℝ)*(S:ℝ)) := by gcongr; linarith
  have hsecond : Cs*((S:ℝ)*U) ≤ (Ce+Cs)*F*((S:ℝ)*U) := by
    have hco : Cs ≤ (Ce+Cs)*F := by nlinarith only [mul_le_mul_of_nonneg_left hF (show 0 ≤ Ce+Cs by linarith),hCe]
    exact mul_le_mul_of_nonneg_right hco (by positivity)
  change _ ≤ (Ce+Cs)*F*(((k*k+1:ℕ):ℝ)*(S:ℝ)+(S:ℝ)*U)
  nlinarith only [htotal,hfirst,hsecond]

end NLAFFTClientCoefficientLogRuntime
