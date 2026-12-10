module

public import SpectralRegularisation.Implementation.BrentKungPowerTableAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungModularPowerAlgebra
open Polynomial
variable {K : Type*} [Field K]

theorem mod_idempotent (M a : K[X]) : (a%M)%M=a%M := by
  by_cases hM : M=0
  · simp [hM]
  · exact (Polynomial.mod_eq_self_iff hM).2 (Polynomial.degree_mod_lt a hM)

theorem reduced_left_product (M a b : K[X]) :
    ((a%M)*b)%M=(a*b)%M := by
  calc
    ((a%M)*b)%M=((a%M)%M*(b%M))%M := Polynomial.mul_mod _ _ _
    _=((a%M)*(b%M))%M := by rw [mod_idempotent]
    _=(a*b)%M := (Polynomial.mul_mod _ _ _).symm

theorem reduced_power (M b : K[X]) (n : ℕ) : ((b%M)^n)%M=(b^n)%M := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    calc
      ((b%M)^n*(b%M))%M=(((b%M)^n)%M*((b%M)%M))%M := Polynomial.mul_mod _ _ _
      _=((b^n%M)*(b%M))%M := by rw [ih,mod_idempotent]
      _=(b^n*b)%M := (Polynomial.mul_mod _ _ _).symm

theorem binary_recombine (M acc base : K[X]) (q r : ℕ) :
    (((acc*base^r)%M)*((base*base)%M)^q)%M=(acc*base^(2*q+r))%M := by
  calc
    (((acc*base^r)%M)*((base*base)%M)^q)%M=
        (((acc*base^r)%M)%M*(((base*base)%M)^q%M))%M := Polynomial.mul_mod _ _ _
    _=((acc*base^r)%M*((base*base)^q%M))%M := by rw [mod_idempotent,reduced_power]
    _=((acc*base^r)*(base*base)^q)%M := (Polynomial.mul_mod _ _ _).symm
    _=(acc*base^(2*q+r))%M := by
      congr 1
      rw [pow_add,pow_mul,pow_two]
      ring

def binaryAccumulator (M acc base : K[X]) (bit : ℕ) : K[X] :=
  if bit=0 then acc else (acc*base)%M

theorem binary_step (M acc base : K[X]) (n : ℕ) (hAcc : acc%M=acc) :
    (binaryAccumulator M acc base (n%2)*((base*base)%M)^(n/2))%M=(acc*base^n)%M := by
  have hBits : n%2=0 ∨ n%2=1 := by omega
  have hSplit : n=2*(n/2)+n%2 := by omega
  calc
    (binaryAccumulator M acc base (n%2)*((base*base)%M)^(n/2))%M=
        (acc*base^(2*(n/2)+n%2))%M := by
      rcases hBits with h0|h1
      · simpa [binaryAccumulator,h0,hAcc] using binary_recombine M acc base (n/2) 0
      · simpa [binaryAccumulator,h1] using binary_recombine M acc base (n/2) 1
    _=(acc*base^n)%M := by rw [←hSplit]

theorem binaryAccumulator_degree (e : ℕ) (M acc base : K[X]) (bit : ℕ)
    (hM : M.Monic) (hDegree : M.natDegree=e) (hAcc : acc.degree<(e:WithBot ℕ)) :
    (binaryAccumulator M acc base bit).degree<(e:WithBot ℕ) := by
  unfold binaryAccumulator
  split_ifs
  · exact hAcc
  · simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_mod_lt (acc*base) hM.ne_zero

theorem squareResidue_degree (e : ℕ) (M base : K[X]) (hM : M.Monic) (hDegree : M.natDegree=e) :
    ((base*base)%M).degree<(e:WithBot ℕ) := by
  simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_mod_lt (base*base) hM.ne_zero

end NLABrentKungModularPowerAlgebra
