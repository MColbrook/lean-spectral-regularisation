module

/- Attributed adaptation of BatchedCoreStoppedSquareRateWork.
   The actual square budget and its checked linear-overhead inequality are
   reused.  The coefficient-degree factor is now linear, with logarithmic
   factors supplied by the actual quotient-FFT coefficient clients. -/
public import SpectralRegularisation.Implementation.FFTClientCoefficientLogRuntimeWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedGridClockWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchedCoreStoppedSquareRate
open NLAFFTClientBatchedCoreStoppedGridClock NLAFFTClientScalarLogBounds

theorem squareBudget_separated (q R : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ, 2 < ω ∧ ω < (119/50:ℝ) ∧ 0 < C ∧ ∀ K g h : ℕ, 0 < g → 0 < h →
      (squareBudget K q R g h:ℝ) ≤
        C*(logSize (h+2):ℝ)^5*
          (((g*g+1:ℕ):ℝ)*(h+2:ℕ)+(h+2:ℕ)*(max 1 g:ℕ)^ω) := by
  obtain ⟨ω,C,hω,hωp,hC,hCoeff⟩ :=
    NLAFFTClientCoefficientLogRuntime.coefficient_clock_separated q R hq hRank hGap
  refine ⟨ω,C+20000,hω,hωp,by positivity,?_⟩
  intro K g h hg hh
  let S := h+2
  let F : ℝ := (logSize S:ℝ)^5
  let E : ℝ := ((g*g+1:ℕ):ℝ)*(S:ℝ)+(S:ℝ)*(max 1 g:ℕ)^ω
  have hF : 1 ≤ F := by
    change (1:ℝ) ≤ (logSize S:ℝ)^5
    have ht := Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge S)) 5
    simp only [one_pow] at ht
    exact_mod_cast ht
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hH : (h:ℝ) ≤ (S:ℝ) := by dsimp only [S]; exact_mod_cast (by omega : h ≤ h+2)
  have hFirst : (g:ℝ)*(g:ℝ)*(h:ℝ) ≤ E := by
    have hm := mul_le_mul_of_nonneg_left hH (show (0:ℝ) ≤ (g:ℝ)*(g:ℝ) by positivity)
    have hs : (0:ℝ) ≤ S := Nat.cast_nonneg _
    have hz : (0:ℝ) ≤ (S:ℝ)*(max 1 g:ℕ)^ω := by positivity
    dsimp only [E]
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    nlinarith only [hm,hs,hz]
  have hFE : E ≤ F*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hF hE
  have hSquare : (squareBudget K q R g h:ℝ) ≤
      (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R g h:ℝ)+
        20000*(g:ℝ)*(g:ℝ)*(h:ℝ) := by
    exact_mod_cast squareBudget_bound K q R g h hg hh
  have hc := hCoeff K g h
  change (NLAFFTClientPolynomialMatrixCoefficientExecution.coefficientClock K q R g h:ℝ) ≤ C*F*E at hc
  change (squareBudget K q R g h:ℝ) ≤ (C+20000)*F*E
  nlinarith only [hSquare,hc,hFirst,hFE]

end NLAFFTClientBatchedCoreStoppedSquareRate
