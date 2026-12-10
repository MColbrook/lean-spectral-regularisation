module

public import SpectralRegularisation.Implementation.RootFirstIndividualSeedSizeWork
public import SpectralRegularisation.Implementation.RootRepeatedReferenceGapWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootOldPoleBasisDyadic NLARootOldPoleScaleLower NLAMatrixMemoryRefinement NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem general_threshold_dyadic {n L b : ℕ} (X W : CMatrix n) (hn : 1≤n) (hN : (n:ℝ)≤(2:ℝ)^L)
    (hx : ‖X‖≤(2:ℝ)^b) (hw : ‖W‖≤(2:ℝ)^b) :
    ((2:ℝ)^(5*L+2*b+9))⁻¹ ≤ threshold X W := by
  let P:ℝ:=(2:ℝ)^(3*L+2*b+1)
  have x : (n:ℝ)*(1+frobeniusSquared X)≤P:=field_denominator_dyadic hn hN X hx
  have w : (n:ℝ)*(1+frobeniusSquared W)≤P:=field_denominator_dyadic hn hN W hw
  have n0:=Nat.cast_nonneg n (α:=ℝ)
  have npos : (0:ℝ)<n:=by exact_mod_cast (by omega : 0<n)
  have pos : 0<100*(n:ℝ)^3*(1+frobeniusSquared X+frobeniusSquared W):=by
    have:=frobeniusSquared_nonneg X;have:=frobeniusSquared_nonneg W;positivity
  unfold threshold
  rw [one_div]
  apply inv_anti₀ pos
  have tw : (n:ℝ)*(1+frobeniusSquared X+frobeniusSquared W)≤2*P:=by linarith only [x,w,n0]
  calc
    _ = (100*(n:ℝ)^2)*((n:ℝ)*(1+frobeniusSquared X+frobeniusSquared W)) := by ring
    _ ≤ (100*((2:ℝ)^L)^2)*(2*P) := mul_le_mul (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ n0 hN 2) (by norm_num)) tw (by have:=frobeniusSquared_nonneg X;have:=frobeniusSquared_nonneg W;positivity) (by positivity)
    _ ≤ 256*((2:ℝ)^L)^2*P := by dsimp only [P];nlinarith only [mul_nonneg (sq_nonneg ((2:ℝ)^L)) (show 0≤(2:ℝ)^(3*L+2*b+1) by positivity)]
    _ = _ := by
      dsimp only [P]
      rw [show (256:ℝ)=(2:ℝ)^8 by norm_num,←pow_mul,←pow_add,←pow_add]
      congr 1 <;> omega

end NLARootFirstIndividualUpdate
end
