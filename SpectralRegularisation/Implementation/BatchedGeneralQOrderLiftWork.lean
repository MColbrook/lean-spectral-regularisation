module

public import SpectralRegularisation.Implementation.BatchedModularPaddingWork

@[expose] public section

/-! A constant-factor coefficient-order lift. Neither rank nor RHS count
is enlarged. The actual padding/crop client must still execute the arrays. -/
noncomputable section
namespace NLABatchedGeneralQOrderLift
open Polynomial
open scoped BigOperators

def order (n : ℕ) : ℕ:=2*n+2
def truncation (n : ℕ) : ℕ:=n-1
def gap (n : ℕ) : ℕ:=order n-truncation n
def quotientCount (n : ℕ) : ℕ:=2*n-2
def coreCount (n : ℕ) : ℕ:=gap n+quotientCount n

theorem order_positive (n : ℕ) : 0<order n := by dsimp only [order];omega
theorem weight_count_le (n : ℕ) : n≤order n := by dsimp only [order];omega
theorem truncation_le (n : ℕ) : truncation n≤order n := by dsimp only [order,truncation];omega
theorem gap_add (n : ℕ) : gap n+truncation n=order n := Nat.sub_add_cancel (truncation_le n)
theorem order_linear (n : ℕ) : order n≤4*(n+1) := by dsimp only [order];omega
theorem core_count_bound (n : ℕ) : coreCount n≤4*order n := by dsimp only [coreCount,gap,order,truncation,quotientCount];omega

theorem weighted_shift {alpha beta : ℕ} (n : ℕ)
    (U V : Fin alpha → Polynomial ℂ) (W : Fin beta → Polynomial ℂ) (j : Fin beta) :
    (∑ a,U a*((X^(gap n)*V a*W j)%ₘX^(order n)))=
      X^(gap n)*(∑ a,U a*((V a*W j)%ₘX^(truncation n))) := by
  have h:=congrFun (NLABatchedModularPadding.weighted_shifted_remainders (gap n)
    (X^(truncation n)) U V W (Polynomial.monic_X_pow _)) j
  have hp : (X^(gap n):Polynomial ℂ)*X^(truncation n)=X^(order n) := by rw [←pow_add,gap_add]
  simpa only [hp] using h

theorem crop_shifted_coeff (n k : ℕ) (p : Polynomial ℂ) :
    (X^(gap n)*p).coeff (gap n+k)=p.coeff k := by
  rw [Polynomial.coeff_X_pow_mul',if_pos (by omega : gap n≤gap n+k)]
  simp only [Nat.add_sub_cancel_left]

end NLABatchedGeneralQOrderLift
