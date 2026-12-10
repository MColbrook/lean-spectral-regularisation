module

public import SpectralRegularisation.Implementation.RootGeneralCofactorRateWork
public import SpectralRegularisation.Implementation.RootGeneralTransformEnvelopeWork

@[expose] public section

/-! A common rank cap controls general cofactor selection, with the literal
fifth-power cost and the existing fixed polylogarithm. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open NLAFFTClientReferenceScalarLog NLALocalIterationQueryTableLog NLAFFTClientBatchedCoreArbitraryLogScale
  NLAFFTClientCauchyWholeLogClock

def cofactorWeight (n k : ℕ) : ℝ := logSix n*(n:ℝ)*((k:ℝ)+1)^5

theorem cofactor_pair_rate (n r s k query : ℕ) (hn : 1≤n) (hr : r≤k) (hs : s≤k) (hk : k≤n) :
    (NLAFFTClientResolventCofactorPairProgram.clock 32 n r s n query:ℝ) ≤
      4000*adoptionEnvelope n k+(10000+6*(tableConstant:ℝ))*cofactorWeight n k := by
  have bound:=(Nat.cast_le (α:=ℝ)).2 (cofactor_pair_cap n r s k query hr hs hk)
  push_cast at bound
  have rn : (1:ℝ)≤n := by exact_mod_cast hn
  have side : ((n:ℝ)+1)^2≤4*(n:ℝ)^2 := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  have smaller : (n:ℝ)+1≤2*(n:ℝ) := by linarith
  have lg:=logSix_ge_one n
  have logn:=mul_le_mul_of_nonneg_right lg (Nat.cast_nonneg n)
  have ln : 0≤logSix n*(n:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have large : ((k:ℝ)+1)^2 ≤ ((k:ℝ)+1)^5 := by
    apply pow_le_pow_right₀ (by have:=Nat.cast_nonneg (α:=ℝ) k;linarith) (by decide)
  have deg : (degreeWeight n:ℝ) ≤ 3*logSix n*(n:ℝ) := degree_factor_bound _ hn
  have a:=mul_le_mul_of_nonneg_right smaller (by positivity : 0≤((k:ℝ)+1)^5)
  have b:=mul_le_mul_of_nonneg_right logn (by positivity : 0≤((k:ℝ)+1)^5)
  have tt:=mul_le_mul large deg (Nat.cast_nonneg _) (by positivity : 0≤((k:ℝ)+1)^5)
  have ttt:=mul_le_mul_of_nonneg_left tt (by positivity : 0≤(2:ℝ)*(tableConstant:ℝ))
  have area:=area_le_envelope n k
  unfold cofactorWeight
  nlinarith only [bound,side,area,a,b,ttt]

theorem adoptionEnvelope_mono (n r k : ℕ) (hr : r≤k) : adoptionEnvelope n r ≤ adoptionEnvelope n k := by
  have cap : max 1 r ≤ max 1 k := max_le_max_left _ hr
  have rp : ((max 1 r:ℕ):ℝ)^(19/50:ℝ) ≤ ((max 1 k:ℕ):ℝ)^(19/50:ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast cap) (by norm_num)
  unfold adoptionEnvelope
  have lo : 0≤logSix n := by have:=logSix_ge_one n;linarith
  gcongr

end NLARootGeneralGenerator
end
