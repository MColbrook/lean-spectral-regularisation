module

public import SpectralRegularisation.Implementation.ToomBackendRuntimeWork
public import SpectralRegularisation.Implementation.TaylorTranslationRuntimeWork
public import SpectralRegularisation.Implementation.RootCirclePreparationExecutionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.CandidateRootClock
open NLAToomRootExecution NLAToomProductBackend NLAToomRootProgram NLAFixedArityToom

/-- Sharpen the existing radix-two program using its three recursive children.
The integer inequality 3^4 <= 2^7 is checked by the kernel. -/
theorem radix_two_root_clock (count : ℕ) (positive : 0<count) :
    (rootClock 2 count:ℝ)≤(4*rootConstant 2:ℕ)*(count:ℝ)^(7/4:ℝ) := by
  let d:=Nat.clog 2 count
  have raw:=rootClock_le_leaf_count 2 count (by decide)
  have leaf:((3:ℕ)^d)^4≤((2:ℕ)^d)^7:=by
    calc
      _ = ((3:ℕ)^4)^d:=by rw [←pow_mul,←pow_mul,Nat.mul_comm d 4]
      _ ≤ ((2:ℕ)^7)^d:=Nat.pow_le_pow_left (by norm_num) d
      _ = _:=by rw [←pow_mul,←pow_mul,Nat.mul_comm 7 d]
  have padded:(2:ℕ)^d≤2*count:=by
    have h:=paddedCount_lt_radix_mul 2 count (by decide)
    simpa only [paddedCount,paddingLevel,d,Nat.max_eq_right positive] using h.le
  have integer:(rootClock 2 count)^4≤(4*rootConstant 2)^4*count^7:=by
    calc
      _ ≤(rootConstant 2*3^d)^4:=Nat.pow_le_pow_left (by simpa only [d] using raw) 4
      _ =(rootConstant 2)^4*(3^d)^4:=by rw [mul_pow]
      _ ≤(rootConstant 2)^4*(2^d)^7:=Nat.mul_le_mul_left _ leaf
      _ ≤(rootConstant 2)^4*(2*count)^7:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_left padded 7)
      _ ≤(4*rootConstant 2)^4*count^7:=by ring_nf;omega
  have cast:(rootClock 2 count:ℝ)^4≤((4*rootConstant 2:ℕ):ℝ)^4*(count:ℝ)^7:=by exact_mod_cast integer
  have power:((count:ℝ)^(7/4:ℝ))^4=(count:ℝ)^7:=by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg count)];norm_num
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg (rootClock 2 count)) (by positivity) (show (4:ℕ)≠0 by decide)).mp
  rw [mul_pow,power]
  exact cast

def preparationCoefficient : ℝ := (4*rootConstant 2:ℕ)+230

theorem radix_two_preparation_clock (n : ℕ) :
    (NLARootCirclePreparationExecution.preparationClock 2 n:ℝ)≤
      preparationCoefficient*((n:ℝ)+1)^(7/4:ℝ) := by
  have h:=radix_two_root_clock (n+1) (by omega)
  have log:Nat.clog 2 (n+1)≤n+1:=Nat.clog_le_of_le_pow (Nat.le_of_lt (show n+1<2^(n+1) from Nat.lt_two_pow_self))
  have nbase:(1:ℝ)≤(n:ℝ)+1:=by have:=Nat.cast_nonneg n (α:=ℝ);linarith
  have linear:((n:ℝ)+1)≤((n:ℝ)+1)^(7/4:ℝ):=by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      nbase (show (1:ℝ)≤7/4 by norm_num)
  have one:(1:ℝ)≤((n:ℝ)+1)^(7/4:ℝ):=le_trans nbase linear
  have logReal:(Nat.clog 2 (n+1):ℝ)≤(n:ℝ)+1:=by exact_mod_cast log
  unfold NLARootCirclePreparationExecution.preparationClock NLATaylorTranslationExecution.clock preparationCoefficient
  push_cast at h ⊢
  nlinarith only [h,linear,one,logReal]
#print axioms radix_two_root_clock
#print axioms radix_two_preparation_clock
end NLARootBatch.CandidateRootClock
end
