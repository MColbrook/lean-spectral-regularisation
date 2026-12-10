module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredWeightedPhaseClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredAcceptedDiscriminantClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootLocalStagePotential NLARootIndividualReference NLAExternalUniformMatrixBackend
def acceptedSignedConstant (be:UniformBackend):ℝ:=4*(acceptedDiscriminantConstant be+acceptedWeightedConstant)
theorem accepted_signed_constant_positive (be:UniformBackend):0<acceptedSignedConstant be:=by
  have g:=NLABrentKungDiscriminantRuntime.clockConstant_positive be
  have w:=NLAPhaseWeightRuntime.clockConstant_positive 7
  have c:=NLAPhaseMultipointRuntime.clockConstant_positive 7
  have m:=NLAPolynomialMultipointRuntime.clockConstant_positive 7
  unfold acceptedSignedConstant acceptedDiscriminantConstant acceptedWeightedConstant acceptedTransformConstant;positivity
theorem accepted_signed_phase_clock (be:UniformBackend)(p:Parameters){Ab A:ℕ}(amp:(Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)))
    (ad:A≤2*Ab):NLADiscriminantPaddedPrefix.gClock be p.n+NLAFastComputedPhaseRuntime.costBound 7 Ab A (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10≤
      acceptedSignedConstant be*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^4:=by
  have g:=accepted_discriminant_clock be p
  have w:=accepted_weighted_phase_clock p amp ad
  have h2: (2:ℝ)≤p.n:=by exact_mod_cast p.order
  have n1:(1:ℝ)≤p.n:=by linarith
  have n0:(0:ℝ)≤p.n:=by linarith
  have lift:((p.n:ℝ)+1)^(19/10:ℝ)≤4*(p.n:ℝ)^(1+545/576:ℝ):=by
    calc _ ≤ (2*(p.n:ℝ))^(19/10:ℝ):=Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
         _ = (2:ℝ)^(19/10:ℝ)*(p.n:ℝ)^(19/10:ℝ):=Real.mul_rpow (by norm_num) n0
         _ ≤ (2:ℝ)^2*(p.n:ℝ)^(1+545/576:ℝ):=mul_le_mul (by simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (19/10:ℝ)≤2)) (Real.rpow_le_rpow_of_exponent_le n1 (by norm_num)) (Real.rpow_nonneg n0 _) (by norm_num)
         _ = _:=by norm_num
  have plus:0≤acceptedDiscriminantConstant be+acceptedWeightedConstant:=by
    have :=accepted_signed_constant_positive be;unfold acceptedSignedConstant at this;linarith
  have total:=add_le_add g w
  rw [←add_mul] at total
  have r:=mul_le_mul_of_nonneg_right lift (show 0≤((p.L:ℝ)+1)^4 by positivity)
  have both:=mul_le_mul_of_nonneg_left r plus
  unfold acceptedPhaseRate at total
  unfold acceptedSignedConstant
  linarith only [total,both]
end NLARootBatch.LocalTarget
end
