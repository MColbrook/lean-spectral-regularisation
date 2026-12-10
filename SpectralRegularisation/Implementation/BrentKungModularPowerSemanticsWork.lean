module

public import SpectralRegularisation.Implementation.BrentKungModularPowerAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerSemantics
open Polynomial NLABrentKungModularPowerAlgebra
variable {K : Type*} [Field K]

/-- Proof-side binary recursion; the controller computes the two natural
quotient/remainder values using ordinary index subtraction instructions. -/
def binaryResult (M acc base : K[X]) (n : ℕ) : K[X] :=
  if h : n=0 then acc else
    binaryResult M (binaryAccumulator M acc base (n%2)) ((base*base)%M) (n/2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

theorem binaryResult_degree (e n : ℕ) (M acc base : K[X])
    (hM : M.Monic) (hDegree : M.natDegree=e) (hAcc : acc.degree < (e : WithBot ℕ)) :
    (binaryResult M acc base n).degree < (e : WithBot ℕ) := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | h n ih =>
    rw [binaryResult]
    split_ifs with hZero
    · exact hAcc
    · exact ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hZero) (by decide)) _ _
        (binaryAccumulator_degree e M acc base (n%2) hM hDegree hAcc)

theorem binaryAccumulator_reduced (M acc base : K[X]) (bit : ℕ) (hAcc : acc%M=acc) :
    (binaryAccumulator M acc base bit)%M=binaryAccumulator M acc base bit := by
  unfold binaryAccumulator
  split_ifs
  · exact hAcc
  · exact mod_idempotent _ _

theorem binaryResult_mod (n : ℕ) (M acc base : K[X]) (hAcc : acc%M=acc) :
    binaryResult M acc base n % M=(acc*base^n)%M := by
  induction n using Nat.strong_induction_on generalizing acc base with
  | h n ih =>
    by_cases hZero : n=0
    · simp [binaryResult,hZero,hAcc]
    · rw [binaryResult,dite_eq_right hZero]
      exact (ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero hZero) (by decide)) _ _
        (binaryAccumulator_reduced M acc base (n%2) hAcc)).trans (binary_step M acc base n hAcc)

theorem binaryResult_eq (e n : ℕ) (M acc base : K[X]) (hM : M.Monic)
    (hDegree : M.natDegree=e) (hAcc : acc.degree < (e : WithBot ℕ)) :
    binaryResult M acc base n=(acc*base^n)%M := by
  have hAccReduced : acc%M=acc := (mod_eq_self_iff hM.ne_zero).2 (by
    simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using hAcc)
  have hResultReduced : binaryResult M acc base n % M=binaryResult M acc base n :=
    (mod_eq_self_iff hM.ne_zero).2 (by
      simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using
        binaryResult_degree e n M acc base hM hDegree hAcc)
  rw [←hResultReduced]
  exact binaryResult_mod n M acc base hAccReduced

theorem binaryResult_one (e n : ℕ) (he : 0<e) (M base : K[X])
    (hM : M.Monic) (hDegree : M.natDegree=e) :
    binaryResult M 1 base n=base^n%M := by
  have hOne : (1 : K[X]).degree < (e : WithBot ℕ) := by
    rw [degree_one]
    exact_mod_cast he
  simpa only [one_mul] using binaryResult_eq e n M 1 base hM hDegree hOne

end NLABrentKungModularPowerSemantics
