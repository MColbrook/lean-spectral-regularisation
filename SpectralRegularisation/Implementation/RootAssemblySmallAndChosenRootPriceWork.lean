module

public import SpectralRegularisation.Implementation.RootAssemblySmallAndChosenMiddlePriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthZero
open DeterministicSpectralRegularisation NLARootDepthOne NLARootDepthTwo NLARootCubicMainLogRate NLARootAssemblyPrivateDescent

def smallRootPrice (K:ℝ):ℝ:=23*mainLogCoefficient 1 12+2^20*K
def chosenRootPrice (J V:ℝ):ℝ:=103*mainLogCoefficient 1 12+3*J+3*V

theorem small_root_price {n u:ℕ} {δ K:ℝ} (ord:2≤n) (small:n<2^20) (pos:0<δ) (top:δ≤1) (hK:0≤K)
    (paid:QuarticPaid K n δ u):(↑(3+u:ℕ):ℝ)≤smallRootPrice K*ordinaryRate n δ:=by
  have P:=parent_poly_clock (n:=0) ord (Nat.zero_le n) pos top
  norm_num at P
  have mag:(n:ℝ)≤(2:ℝ)^20:=by exact_mod_cast small.le
  have rate:0≤ordinaryRate n δ:=by unfold ordinaryRate;positivity
  have mul:=mul_le_mul_of_nonneg_right mag (mul_nonneg hK rate)
  have split:K*(n:ℝ)^4*(Real.log ((n:ℝ)/δ))^12=(n:ℝ)*(K*ordinaryRate n δ):=by unfold ordinaryRate;ring
  unfold QuarticPaid at paid
  rw [split] at paid
  unfold smallRootPrice
  push_cast
  nlinarith only [P,paid,mul]

theorem chosen_root_price {n t u:ℕ} {δ J V:ℝ} (ord:2≤n) (pos:0<δ) (top:δ≤1)
    (pilot:(t:ℝ)≤J*ordinaryRate n δ) (branch:(u:ℝ)≤V*ordinaryRate n δ):
    (↑(3+publicChoiceTicks n t u:ℕ):ℝ)≤chosenRootPrice J V*ordinaryRate n δ:=by
  have P:=parent_poly_clock (n:=n) ord le_rfl pos top
  have unit:(1:ℝ)≤((n:ℝ)+1)^3:=one_le_pow₀ (by linarith only [show (0:ℝ)≤n by positivity])
  have priced:=(Nat.cast_le (α:=ℝ)).mpr (upper_public_choice_ticks n t u)
  push_cast at priced ⊢
  unfold chosenRootPrice
  nlinarith only [P,unit,pilot,branch,priced]
end NLARootDepthZero
end
