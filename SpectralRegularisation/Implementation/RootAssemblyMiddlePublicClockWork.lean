module

public import SpectralRegularisation.Implementation.RootAssemblyBranchFromOriginalInputWork
public import SpectralRegularisation.Implementation.RootCubicMainLogRateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open DeterministicSpectralRegularisation NLARootCubicMainLogRate NLARootGlobalExponentBudget
  NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn

def ordinaryRate (n:ℕ) (δ:ℝ):ℝ := (n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12

theorem upper_public_choice_ticks (n tp tc:ℕ):
    publicChoiceTicks n tp tc≤100*(n+1)^3+3*tp+3*tc:=by
  unfold publicChoiceTicks NLALiteralInputCopy.length words
  change 6*(2*(n*n)+2)+17+3*tp+1+(8+1+(6*(2*(n*n)+2)+3))+1+
    (2+3*tc+1+(emitBranchArgs.length+1+(6*(6*(n*n)+2*n)+3)))≤_
  have len:emitBranchArgs.length≤20:=by decide
  nlinarith only [len,Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]

theorem protected_input_clock (n tp:ℕ):
    6*NLALiteralInputCopy.length n+17+3*tp≤40*(n+1)^3+3*tp:=by
  unfold NLALiteralInputCopy.length
  nlinarith only [Nat.zero_le n,Nat.zero_le (n^2),Nat.zero_le (n^3)]

theorem parent_poly_clock {n N:ℕ} {δ:ℝ} (hn:2≤N) (dom:n≤N) (pos:0<δ) (small:δ≤1):
    ((n:ℝ)+1)^3≤mainLogCoefficient 1 12*ordinaryRate N δ:=by
  have bound:=cubic_log_conversion 1 12 N δ (by norm_num) hn pos small
  have low:=Real.log_le_log (by norm_num:(0:ℝ)<2) (ratio_ge_two N δ hn pos small)
  have two:0<Real.log 2:=Real.log_pos (by norm_num)
  have lev:(1:ℝ)≤logBudget ((N:ℝ)/δ):=by
    unfold logBudget
    have v:(1:ℝ)≤Real.log ((N:ℝ)/δ)/Real.log 2:=(le_div_iff₀ two).mpr (by simpa using low)
    linarith only [v]
  have first:((n:ℝ)+1)^3≤((N:ℝ)+1)^3:=by gcongr
  have last:(1:ℝ)≤(logBudget ((N:ℝ)/δ))^12:=one_le_pow₀ lev
  unfold ordinaryRate
  rw [←mul_assoc]
  simpa only [one_mul] using first.trans ((le_mul_of_one_le_right (by positivity) last).trans (by simpa only [one_mul] using bound))

/-- The depth-one tolerance delta/64 costs a single factor 7^12 in the
original input logarithm. No dimension reduction is needed for this cubic bill. -/
theorem shifted_middle_rate {n N:ℕ} {δ:ℝ} (hn:2≤N) (hp:1≤n) (dom:n≤N) (pos:0<δ) (small:δ≤1):
    ordinaryRate n (δ/64)≤7^12*ordinaryRate N δ:=by
  have np:(0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have dr:(n:ℝ)≤N:=by exact_mod_cast dom
  have floor:=Real.log_le_log (by norm_num:(0:ℝ)<2) (ratio_ge_two N δ hn pos small)
  have d1:(1:ℝ)≤(n:ℝ)/δ:=by
    apply (le_div_iff₀ pos).mpr
    have unit:(1:ℝ)≤n:=by exact_mod_cast hp
    linarith only [small,unit]
  have cmp:=Real.log_le_log (div_pos np pos) (div_le_div_of_nonneg_right dr pos.le)
  have eq:Real.log ((n:ℝ)/(δ/64))=6*Real.log 2+Real.log ((n:ℝ)/δ):=by
    rw [show (n:ℝ)/(δ/64)=(2:ℝ)^6*((n:ℝ)/δ) by ring,Real.log_mul (by norm_num) (div_ne_zero np.ne' pos.ne'),Real.log_pow]
    norm_num
  have logcap:Real.log ((n:ℝ)/(δ/64))≤7*Real.log ((N:ℝ)/δ):=by linarith only [eq,cmp,floor]
  have nonneg:0≤Real.log ((n:ℝ)/(δ/64)):=by rw [eq];have:=Real.log_nonneg d1;have:=Real.log_pos (by norm_num:(1:ℝ)<2);positivity
  have lpow:=pow_le_pow_left₀ nonneg logcap 12
  unfold ordinaryRate
  calc
    _ ≤ (N:ℝ)^3*(7*Real.log ((N:ℝ)/δ))^12:=mul_le_mul (pow_le_pow_left₀ np.le dr 3) lpow (by positivity) (by positivity)
    _ = _:=by rw [mul_pow];ring
end NLARootDepthOne
end
