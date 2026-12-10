module

public import SpectralRegularisation.Implementation.BrentKungModularPowerAlgebraWork
public import SpectralRegularisation.Implementation.BrentKungPowerTableAlgebraWork

@[expose] public section

/-! Ghost semantics of the fixed K-round square loop. Neither definition
allocates an array. The actual loop stores only a degree<m remainder. -/
noncomputable section
set_option autoImplicit false
namespace NLADyadicRecoveryPowerAlgebra
open Polynomial

def powerResidue {K : Type*} [Field K] (S : K[X]) (j : ℕ) : K[X] := X^(2^j)%S

def denominator {K : Type*} [Field K] (S : K[X]) (j : ℕ) : K[X] := 1+powerResidue S j

theorem powerResidue_degree {K : Type*} [Field K] (S : K[X]) (m j : ℕ)
    (hS : S.Monic) (hDegree : S.natDegree=m) :
    (powerResidue S j).degree < (m:WithBot ℕ) := by
  simpa only [powerResidue,degree_eq_natDegree hS.ne_zero,hDegree]
    using degree_mod_lt (X^(2^j):K[X]) hS.ne_zero

theorem powerResidue_zero {K : Type*} [Field K] (S : K[X]) (m : ℕ)
    (hS : S.Monic) (hDegree : S.natDegree=m) (hm : 2≤m) : powerResidue S 0=X := by
  have hX : (X:K[X]).degree < (m:WithBot ℕ) := by
    apply (degree_lt_iff_coeff_zero (X:K[X]) m).2
    intro i hi
    have hne : i≠1 := by omega
    simp [Polynomial.coeff_X,Ne.symm hne]
  simp only [powerResidue,pow_zero,pow_one]
  apply (Polynomial.mod_eq_self_iff hS.ne_zero).2
  simpa only [degree_eq_natDegree hS.ne_zero,hDegree] using hX

theorem powerResidue_square {K : Type*} [Field K] (S : K[X]) (j : ℕ) :
    (powerResidue S j*powerResidue S j)%S=powerResidue S (j+1) := by
  unfold powerResidue
  calc
    (X^(2^j)%S*(X^(2^j)%S))%S=((X^(2^j)%S)^2)%S := by rw [pow_two]
    _=((X^(2^j):K[X])^2)%S := NLABrentKungModularPowerAlgebra.reduced_power S _ 2
    _=X^(2^(j+1))%S := by rw [show (2:ℕ)^(j+1)=2^j*2 by rw [pow_succ],pow_mul]

theorem denominator_degree {K : Type*} [Field K] (S : K[X]) (m j : ℕ)
    (hS : S.Monic) (hDegree : S.natDegree=m) (hm : 0 < m) :
    (denominator S j).degree < (m:WithBot ℕ) := by
  apply (degree_lt_iff_coeff_zero (denominator S j) m).2
  intro i hi
  have hp:=(degree_lt_iff_coeff_zero (powerResidue S j) m).1
    (powerResidue_degree S m j hS hDegree) i hi
  have hne : i≠0 := by omega
  simp [denominator,Polynomial.coeff_add,Polynomial.coeff_one,hp,hne]

theorem denominator_eq_mod {K : Type*} [Field K] (S : K[X]) (m j : ℕ)
    (hS : S.Monic) (hDegree : S.natDegree=m) (hm : 0 < m) :
    denominator S j=(1+X^(2^j))%S := by
  have hOne:=NLABrentKungPowerTableAlgebra.powerResidue_zero m S X hm hS hDegree
  change (X^0)%S=1 at hOne
  simp only [pow_zero] at hOne
  simp only [denominator,powerResidue,Polynomial.add_mod,hOne]

end NLADyadicRecoveryPowerAlgebra
end
