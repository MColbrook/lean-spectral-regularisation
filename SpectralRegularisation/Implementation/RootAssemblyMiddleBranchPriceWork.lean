module

public import SpectralRegularisation.Implementation.RootAssemblyMiddlePublicClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootDepthOne
open DeterministicSpectralRegularisation NLARootCubicMainLogRate NLARootAssemblyPrivateDescent

def positiveMiddlePrice (J K:ℝ):ℝ:=3000700*mainLogCoefficient 1 12+21*J+18*(K*13^12)
def emptyMiddlePrice (J Y:ℝ):ℝ:=(286+3*Y)*mainLogCoefficient 1 12+9*J

theorem positive_middle_price {n N tp tc:ℕ} {δ J K:ℝ} (hn:2≤N) (dom:n≤N) (pos:0<δ) (small:δ≤1)
    (pilot:(tp:ℝ)≤J*ordinaryRate N δ)
    (branch:(tc:ℝ)≤2*((6*NLALiteralInputCopy.length n+17+3*tp:ℕ):ℝ)+120+6*(K*13^12)*ordinaryRate N δ+1000000*((n:ℝ)+1)^3):
    (publicChoiceTicks n tp tc:ℝ)≤positiveMiddlePrice J K*ordinaryRate N δ:=by
  have cost:=(Nat.cast_le (α:=ℝ)).mpr (upper_public_choice_ticks n tp tc)
  have copied:=(Nat.cast_le (α:=ℝ)).mpr (protected_input_clock n tp)
  push_cast at cost copied branch
  have poly:=parent_poly_clock hn dom pos small
  have lower:(1:ℝ)≤((n:ℝ)+1)^3:=one_le_pow₀ (by linarith only [show (0:ℝ)≤n by positivity])
  unfold positiveMiddlePrice
  nlinarith only [cost,copied,branch,lower,pilot,poly]

theorem empty_middle_price {n N tp u k:ℕ} {δ J Y:ℝ} (hn:2≤N) (dom:n≤N) (pos:0<δ) (small:δ≤1)
    (hY:0≤Y) (pilot:(tp:ℝ)≤J*ordinaryRate N δ)
    (before:u≤2*tp+6*NLALiteralInputCopy.length n+38) (after:(k:ℝ)≤Y*(n:ℝ)^3):
    (publicChoiceTicks n tp (u+1+k):ℝ)≤emptyMiddlePrice J Y*ordinaryRate N δ:=by
  have cost:=(Nat.cast_le (α:=ℝ)).mpr (upper_public_choice_ticks n tp (u+1+k))
  have copied:=(Nat.cast_le (α:=ℝ)).mpr (protected_input_clock n tp)
  have cu:=(Nat.cast_le (α:=ℝ)).mpr before
  push_cast at cost copied cu
  have poly:=parent_poly_clock hn dom pos small
  have lower:(1:ℝ)≤((n:ℝ)+1)^3:=one_le_pow₀ (by linarith only [show (0:ℝ)≤n by positivity])
  have dim:(n:ℝ)^3≤((n:ℝ)+1)^3:=by gcongr <;> linarith
  have y:=(mul_le_mul_of_nonneg_left (dim.trans poly) hY)
  unfold emptyMiddlePrice
  nlinarith only [cost,copied,cu,after,lower,pilot,poly,y]
end NLARootDepthOne
end
