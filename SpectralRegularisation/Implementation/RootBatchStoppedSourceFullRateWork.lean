module

public import SpectralRegularisation.Implementation.RootBatchSetupExponentBalanceWork
public import SpectralRegularisation.Implementation.RootBatchPricedLoggedSourceWork

@[expose] public section
noncomputable section
namespace NLARootBatch.ReferenceStarter
open NLARootBatch.ExactHead NLARootPhaseParameters
theorem complete_stopped_setup_clock (n τ L C ticks:ℕ)(n1:1≤n)(L1:1≤L)
    (tauUpper:(τ:ℝ)≤2*(n:ℝ)^(23/192:ℝ))
    (cost:ticks≤10000*(n+1)+4+C*n^2*(τ+14)*(L+1)):
    (ticks:ℝ)≤(32*C+20004:ℕ)*(phaseK n:ℝ)*(n:ℝ)^(1+545/576:ℝ)*(L:ℝ)^11 ∧
    (ticks:ℝ)≤(32*C+20004:ℕ)*(n:ℝ)^3*(L:ℝ)^12:=by
  let X:ℝ:=(n:ℝ)^(1+545/576:ℝ)
  let N:ℝ:=n
  have n1':1≤N:=by change (1:ℝ)≤n;exact_mod_cast n1
  have Ln:(1:ℝ)≤L:=by exact_mod_cast L1
  have K1:(1:ℝ)≤phaseK n:=by exact_mod_cast phaseK_positive n
  have K0:(0:ℝ)<phaseK n:=by linarith
  have nX:N≤X:=by
    calc N=N^(1:ℝ):=(Real.rpow_one _).symm
         _≤X:=Real.rpow_le_rpow_of_exponent_le n1' (by norm_num)
  have nx:N≤N^3:=by simpa only [pow_one] using pow_le_pow_right₀ n1' (show 1≤3 by decide)
  have tauN:(τ:ℝ)+14≤16*N:=by
    have := Real.rpow_le_rpow_of_exponent_le n1' (show (23/192:ℝ)≤1 by norm_num)
    rw [Real.rpow_one] at this
    change (τ:ℝ)≤2*N^(23/192:ℝ) at tauUpper
    linarith
  have paid:= (div_le_iff₀ K0).mp (reference_setup_phase_balance n τ n1 tauUpper)
  change N^2*((τ:ℝ)+14)≤16*X*(phaseK n:ℝ) at paid
  have early:N^2*((τ:ℝ)+14)≤16*N^3:=by nlinarith only [mul_le_mul_of_nonneg_left tauN (sq_nonneg N)]
  have poly (d:ℕ)(hd:1≤d):(L:ℝ)+1≤2*(L:ℝ)^d:=by
    have hh:(L:ℝ)≤(L:ℝ)^d:=by simpa only [pow_one] using pow_le_pow_right₀ Ln hd
    linarith
  have eN:N≤N^3*(L:ℝ)^12:=nx.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ Ln))
  have pN:N≤(phaseK n:ℝ)*X*(L:ℝ)^11:=nX.trans ((le_mul_of_one_le_left (by positivity) K1).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ Ln)))
  have ht:=(Nat.cast_le (α:=ℝ)).mpr cost
  push_cast at ht ⊢
  change (ticks:ℝ)≤10000*(N+1)+4+(C:ℝ)*N^2*((τ:ℝ)+14)*((L:ℝ)+1) at ht
  have scale1:=mul_le_mul_of_nonneg_left (mul_le_mul paid (poly 11 (by decide)) (by positivity) (by positivity)) (Nat.cast_nonneg C (α:=ℝ))
  have scale2:=mul_le_mul_of_nonneg_left (mul_le_mul early (poly 12 (by decide)) (by positivity) (by positivity)) (Nat.cast_nonneg C (α:=ℝ))
  change (ticks:ℝ)≤_*(phaseK n:ℝ)*X*(L:ℝ)^11 ∧ (ticks:ℝ)≤_*N^3*(L:ℝ)^12
  constructor <;> linarith only [ht,eN,pN,n1',scale1,scale2]
end NLARootBatch.ReferenceStarter
end
