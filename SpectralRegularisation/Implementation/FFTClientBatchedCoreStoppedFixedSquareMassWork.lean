module

/- Attributed adaptation of BatchedCoreStoppedFixedSquareMassWork.
   The equal-mass inequality is reused at coefficient exponent exactly1;
   no positive power of the coefficient count replaces a logarithm. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedSquareRateWork
public import SpectralRegularisation.Implementation.FFTClientBatchedCoreStoppedPowerMassWork
public import SpectralRegularisation.Implementation.FastRationalSchemeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchedCoreStoppedFixedSquareMass
open NLAFFTClientScalarLogBounds NLAFFTClientBatchedCoreStoppedGridClock
open NLAFFTClientBatchedCoreStoppedPowerMass NLAFFTClientBatchedCoreStoppedSquareRate

def logFactor (n : ℕ) : ℝ := (logSize (n+2):ℝ)^5

theorem logFactor_mono (H n : ℕ) (hn : H ≤ n) : logFactor H ≤ logFactor n := by
  have hl := logSize_mono (H+2) (n+2) (by omega)
  unfold logFactor
  exact_mod_cast Nat.pow_le_pow_left hl 5

theorem logFactor_ge_one (n : ℕ) : 1 ≤ logFactor n := by
  have h := Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge (n+2))) 5
  simp only [one_pow] at h
  unfold logFactor
  exact_mod_cast h

theorem fixed_square_mass (q R : ℕ) (hq : 2 ≤ q) (hRank : q*q ≤ R)
    (hGap : (R:ℝ) < (q:ℝ)^(119/50:ℝ)) :
    ∃ ω C : ℝ, 2 < ω ∧ ω < (119/50:ℝ) ∧ 0 < C ∧
      ∀ K g H n G : ℕ, 0 < g → 0 < H → g*H ≤ n → g ≤ G →
        (squareBudget K q R g H:ℝ) ≤ C*logFactor n*
          ((g:ℝ)*(n:ℝ)*(1+(G:ℝ)^(ω-2))) := by
  obtain ⟨ω,C,hω,hωp,hC,hSquare⟩ := squareBudget_separated q R hq hRank hGap
  refine ⟨ω,32*C,hω,hωp,by positivity,?_⟩
  intro K g H n G hg hH hMass hCap
  have hg' : (1:ℝ) ≤ g := by exact_mod_cast hg
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hm' : (g:ℝ)*(H:ℝ) ≤ n := by exact_mod_cast hMass
  have hCap' : (g:ℝ) ≤ G := by exact_mod_cast hCap
  have he := separated_mass (g:ℝ) (H:ℝ) (n:ℝ) (G:ℝ) 1 ω
    hg' hH' hm' hCap' (by norm_num) (by norm_num) hω.le
  simp only [Real.rpow_one,sub_self,Real.rpow_zero] at he
  have hb := hSquare K g H hg hH
  rw [Nat.max_eq_right (show 1 ≤ g by omega)] at hb
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat] at hb
  have hHn : H ≤ n := by
    have h := Nat.mul_le_mul_right H (show 1 ≤ g by omega)
    omega
  have hf := logFactor_mono H n hHn
  have hf0 : 0 ≤ logFactor H := le_trans (by norm_num) (logFactor_ge_one H)
  have hx : 0 ≤ 32*(g:ℝ)*(n:ℝ)*(1+(G:ℝ)^(ω-2)) := by positivity
  calc
    _ ≤ C*logFactor H*
        (((g:ℝ)*(g:ℝ)+1)*((H:ℝ)+2)+((H:ℝ)+2)*(g:ℝ)^ω) := hb
    _ ≤ C*logFactor H*(32*(g:ℝ)*(n:ℝ)*(1+(G:ℝ)^(ω-2))) :=
      mul_le_mul_of_nonneg_left he (mul_nonneg hC.le hf0)
    _ ≤ C*logFactor n*(32*(g:ℝ)*(n:ℝ)*(1+(G:ℝ)^(ω-2))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf hC.le) hx
    _ = _ := by ring

theorem exists_fixed_square_mass :
    ∃ q R : ℕ, ∃ scheme : NLAFixedRankMatrix.Scheme q R, 2 ≤ q ∧ q*q ≤ R ∧
      ∃ ω C : ℝ, 2 < ω ∧ ω < (119/50:ℝ) ∧ 0 < C ∧
        ∀ K g H n G : ℕ, 0 < g → 0 < H → g*H ≤ n → g ≤ G →
          (squareBudget K q R g H:ℝ) ≤ C*logFactor n*
            ((g:ℝ)*(n:ℝ)*(1+(G:ℝ)^(ω-2))) := by
  obtain ⟨q,R,hq,hRank,hGap,⟨scheme⟩⟩ := NLAFastRationalScheme.exists_fast_rational_scheme
  have hr : q*q ≤ R := by simpa only [pow_two] using hRank
  obtain ⟨ω,C,hω,hωp,hC,hBound⟩ := fixed_square_mass q R hq hr hGap
  exact ⟨q,R,scheme,hq,hr,ω,C,hω,hωp,hC,hBound⟩

end NLAFFTClientBatchedCoreStoppedFixedSquareMass
