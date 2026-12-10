module

public import SpectralRegularisation.Implementation.PolynomialFullGcdNonbaseRateWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterStagesWork

@[expose] public section

/-! Uniform per-round charged bounds from the concrete Toom half-round,
continuation and accumulated-matrix join. No whole execution is assumed. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterClockBudget
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialFullGcdHalfRoundRate

def halfBudget (power size : ℕ) : ℝ := halfRoundRateConstant power*
  ((Nat.clog 2 (2*size+1):ℝ)+1)^2*((2*size:ℕ):ℝ)^exponent power

def nonbaseBudget (power size : ℕ) : ℝ := NLAPolynomialFullGcdNonbaseRate.rateConstant power*
  ((Nat.clog 2 (size+1):ℝ)+1)^2*(size:ℝ)^exponent power

def joinBudget (power size : ℕ) : ℝ :=
  NLAPolynomialFullGcdNonbaseRate.rateConstant power*(size:ℝ)^exponent power

def roundBudget (power size : ℕ) : ℝ := 2*halfBudget power size+
  nonbaseBudget power size+joinBudget power size+100

theorem halfBudget_nonnegative (power size : ℕ) : 0 ≤ halfBudget power size := by
  have h:=le_of_lt (halfRoundRateConstant_positive power)
  unfold halfBudget
  positivity

theorem nonbaseBudget_nonnegative (power size : ℕ) : 0 ≤ nonbaseBudget power size := by
  have h:=le_of_lt (NLAPolynomialFullGcdNonbaseRate.rateConstant_positive power)
  unfold nonbaseBudget
  positivity

theorem joinBudget_nonnegative (power size : ℕ) : 0 ≤ joinBudget power size := by
  have h:=le_of_lt (NLAPolynomialFullGcdNonbaseRate.rateConstant_positive power)
  unfold joinBudget
  positivity

theorem roundBudget_positive (power size : ℕ) : 0 < roundBudget power size := by
  have h:=halfBudget_nonnegative power size
  have n:=nonbaseBudget_nonnegative power size
  have j:=joinBudget_nonnegative power size
  unfold roundBudget
  linarith

theorem half_rate_le (power size raw : ℕ) (hr : raw ≤ 2*size) :
    halfRoundRateConstant power*((Nat.clog 2 (raw+1):ℝ)+1)^2*(raw:ℝ)^exponent power ≤
      halfBudget power size := by
  have hA:=le_of_lt (halfRoundRateConstant_positive power)
  have hp : 0 ≤ exponent power := by unfold exponent;positivity
  have hlog:=Nat.clog_mono_right 2 (Nat.add_le_add_right hr 1)
  unfold halfBudget
  gcongr

theorem nonbase_rate_le (power size raw C D : ℕ) (ha : 0 < power) (hs : 0 < size)
    (hr : raw ≤ 2*size) (hD : 1 ≤ D) (hDC : D ≤ C) (hC : C ≤ size) :
    (NLAPolynomialFullGcdNonbaseProgram.nonbaseClock (2^power) raw C D:ℝ) ≤
      nonbaseBudget power size := by
  simpa only [nonbaseBudget,Nat.cast_add,Nat.cast_one] using
    NLAPolynomialFullGcdNonbaseRate.nonbaseClock_with_rate power ha size raw C D hs hr hD hDC hC

theorem join_rate_le (power size : ℕ) (ha : 0 < power) (hs : 0 < size) :
    ((8*NLAToomRootExecution.rootClock (2^power) (2*size)+228*(2*size)+88*(2*(2*size)-1)+673:ℕ):ℝ) ≤
      joinBudget power size := by
  exact NLAPolynomialFullGcdNonbaseRate.matrixJoinClock_with_rate power ha size hs

theorem base_rate_le (power size : ℕ) (ha : 0 < power) (hs : 0 < size) :
    ((8*NLAToomRootExecution.rootClock (2^power) (2*size)+228*(2*size)+88*(2*(2*size)-1)+684:ℕ):ℝ) ≤
      joinBudget power size+11 := by
  have heq : 8*NLAToomRootExecution.rootClock (2^power) (2*size)+228*(2*size)+88*(2*(2*size)-1)+684=
      (8*NLAToomRootExecution.rootClock (2^power) (2*size)+228*(2*size)+88*(2*(2*size)-1)+673)+11 := by omega
  rw [heq,Nat.cast_add,Nat.cast_ofNat]
  linarith only [join_rate_le power size ha hs]

end NLAPolynomialFullGcdOuterClockBudget
end
