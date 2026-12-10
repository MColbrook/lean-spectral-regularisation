module

public import SpectralRegularisation.Implementation.RootAssemblyCompactedMiddlePriceContractWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open DeterministicSpectralRegularisation NLARootDepthTwo NLARootCubicMainLogRate NLARootAssemblyPrivateDescent

def smallMiddlePrice (K:ℝ):ℝ:=23*mainLogCoefficient 1 12+(((2:ℝ)^20*K)*7^12)
def chosenMiddlePrice (J V:ℝ):ℝ:=103*mainLogCoefficient 1 12+3*(J*7^12)+3*V

/-- Below the fixed manuscript cutoff, one power of a quartic dimension
cost is bounded by the fixed constant 2^20. The size-test instructions and
the possible scalar path are included. -/
theorem parent_price_small {n t:ℕ} {η K:ℝ} (posN:0<n) (small:n<2^20) (hK:0≤K) (paid:QuarticPaid K n η t):
    ParentPrice (smallMiddlePrice K) n η (3+t):=by
  intro N δ hn dom first tol pos top
  subst η
  have P:=parent_poly_clock (n:=0) hn (Nat.zero_le N) pos top
  norm_num at P
  have shifted:=shifted_middle_rate hn posN dom pos top
  have mag:(n:ℝ)≤(2:ℝ)^20:=by exact_mod_cast small.le
  have nr:0≤ordinaryRate n (δ/64):=by unfold ordinaryRate;positivity
  have firstBill:=mul_le_mul_of_nonneg_right mag (mul_nonneg hK nr)
  have lastBill:=mul_le_mul_of_nonneg_left shifted (mul_nonneg (by positivity:(0:ℝ)≤2^20) hK)
  have split:K*(n:ℝ)^4*(Real.log ((n:ℝ)/(δ/64)))^12=(n:ℝ)*(K*ordinaryRate n (δ/64)):=by unfold ordinaryRate;ring
  unfold QuarticPaid at paid
  rw [split] at paid
  unfold smallMiddlePrice
  push_cast
  nlinarith only [P,paid,firstBill,lastBill]

/-- Price the physical size test, real flagged pilot, protected rerun of the
selected branch, and actual public copy against the original parent. -/
theorem parent_price_choose {n t u:ℕ} {η J V:ℝ} (posN:0<n) (hJ:0≤J)
    (pilot:(t:ℝ)≤J*ordinaryRate n η) (branch:ParentPrice V n η u):
    ParentPrice (chosenMiddlePrice J V) n η (3+publicChoiceTicks n t u):=by
  intro N δ hn dom first tol pos top
  have P:=parent_poly_clock hn dom pos top
  have unit:(1:ℝ)≤((n:ℝ)+1)^3:=one_le_pow₀ (by linarith only [show (0:ℝ)≤n by positivity])
  have shifted:=mul_le_mul_of_nonneg_left (shifted_middle_rate hn posN dom pos top) hJ
  rw [tol] at pilot
  have chosen:=branch N δ hn dom first tol pos top
  have priced:=(Nat.cast_le (α:=ℝ)).mpr (upper_public_choice_ticks n t u)
  push_cast at priced ⊢
  unfold chosenMiddlePrice
  nlinarith only [P,unit,pilot,shifted,chosen,priced]
end NLARootDepthOne
end
