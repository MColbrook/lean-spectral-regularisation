module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredAcceptedTransformWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootLocalStagePotential NLARootIndividualReference NLAExternalUniformMatrixBackend
def acceptedDiscriminantConstant (be:UniformBackend):ℝ:=12000000*NLABrentKungDiscriminantRuntime.clockConstant be+101
theorem accepted_discriminant_clock (be:UniformBackend)(p:Parameters):
    NLADiscriminantPaddedPrefix.gClock be p.n≤acceptedDiscriminantConstant be*acceptedPhaseRate p:=by
  let e:=NLABrentKungBlockRuntime.projectionExponent be
  let N:ℝ:=(p.n:ℝ)+1
  let L:ℝ:=(p.L:ℝ)+1
  have hn:1≤N:=by dsimp only [N];linarith only [Nat.cast_nonneg p.n (α:=ℝ)]
  have hl:1≤L:=by dsimp only [L];linarith only [Nat.cast_nonneg p.L (α:=ℝ)]
  have ex:=NLABrentKungBlockRuntime.projectionExponent_bounds be
  have e19:e≤(19/10:ℝ):=by dsimp only [e];linarith only [ex.2]
  have e2:e≤(2:ℝ):=by linarith only [e19]
  have pow128:(128:ℝ)^e≤128^2:=by simpa only [Real.rpow_two] using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤128) e2
  have powN:=Real.rpow_le_rpow_of_exponent_le hn e19
  have N0:0≤N:=by linarith only [hn]
  have pwr:((128*(p.n+1):ℕ):ℝ)^e≤16384*N^(19/10:ℝ):=by
    push_cast;change (128*N)^e≤_;rw [Real.mul_rpow (by norm_num : (0:ℝ)≤128) N0]
    calc _ ≤ (128:ℝ)^2*N^(19/10:ℝ):=mul_le_mul pow128 powN (Real.rpow_nonneg N0 e) (by norm_num)
         _ = _:=by norm_num
  have np:p.n+1≤2^p.L:=(Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (dimension_log_within_level p))
  have lg: Nat.clog 2 (128*(p.n+1))≤p.L+7:=by
    apply Nat.clog_le_of_le_pow;rw [pow_add];norm_num;omega
  have lgr:(Nat.clog 2 (128*(p.n+1)):ℝ)+2≤9*L:=by
    have cast: (Nat.clog 2 (128*(p.n+1)):ℝ)≤(p.L:ℝ)+7:=by exact_mod_cast lg
    dsimp only [L];linarith only [cast,Nat.cast_nonneg p.L (α:=ℝ)]
  have cube:=pow_le_pow_left₀ (by positivity : 0≤(Nat.clog 2 (128*(p.n+1)):ℝ)+2) lgr 3
  have lift:L^3≤L^4:=by simpa only [pow_succ L 3] using (le_mul_of_one_le_right (show 0≤L^3 by positivity) hl)
  have coupled:=mul_le_mul cube pwr (Real.rpow_nonneg (by positivity) e) (by positivity)
  have normpos:=Real.rpow_nonneg N0 (19/10:ℝ)
  have extra:=mul_le_mul_of_nonneg_right lift normpos
  have major:NLABrentKungGeneralRuntime.majorant be (NLABrentKungDiscriminantRuntime.rateSize p.n)≤12000000*acceptedPhaseRate p:=by
    change _ ≤12000000*(N^(19/10:ℝ)*L^4)
    dsimp only [NLABrentKungGeneralRuntime.majorant,NLABrentKungDiscriminantRuntime.rateSize]
    change _*(((128*(p.n+1):ℕ):ℝ)^e)≤_
    nlinarith only [coupled,extra,mul_nonneg normpos (show 0≤L^4 by positivity)]
  have lin:N≤N^(19/10:ℝ):=by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn (by norm_num : (1:ℝ)≤19/10)
  have NR:N≤acceptedPhaseRate p:=lin.trans (le_mul_of_one_le_right normpos (one_le_pow₀ hl))
  have nr:(p.n:ℝ)≤acceptedPhaseRate p:=by dsimp only [N] at NR;linarith
  have one:1≤acceptedPhaseRate p:=hn.trans NR
  have pos:=NLABrentKungDiscriminantRuntime.clockConstant_positive be
  have g:=mul_le_mul_of_nonneg_left major pos.le
  unfold NLADiscriminantPaddedPrefix.gClock acceptedDiscriminantConstant
  nlinarith only [nr,one,g]
end NLARootBatch.LocalTarget
end
