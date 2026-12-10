module

public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Tactic

@[expose] public section

/-! Mathematical values maintained by the executed repeated modular-product
loop. No root list, power table or execution witness is supplied at runtime. -/

noncomputable section
namespace NLABrentKungPowerTableAlgebra
open Polynomial
variable {K : Type*} [Field K]

def powerResidue (M s : K[X]) (j : ℕ) : K[X] := s^j % M

theorem powerResidue_zero (e : ℕ) (M s : K[X]) (he : 0<e)
    (hM : M.Monic) (hDegree : M.natDegree=e) : powerResidue M s 0=1 := by
  unfold powerResidue
  rw [pow_zero]
  apply (mod_eq_self_iff hM.ne_zero).mpr
  rw [degree_one,degree_eq_natDegree hM.ne_zero,hDegree]
  exact_mod_cast he

theorem powerResidue_support (e j : ℕ) (M s : K[X])
    (hM : M.Monic) (hDegree : M.natDegree=e) :
    (powerResidue M s j).degree < (e : WithBot ℕ) := by
  unfold powerResidue
  simpa only [degree_eq_natDegree hM.ne_zero,hDegree] using degree_mod_lt (s^j) hM.ne_zero

theorem powerResidue_succ (M s : K[X]) (j : ℕ) (hM : M ≠ 0) :
    (powerResidue M s j*s)%M=powerResidue M s (j+1) := by
  unfold powerResidue
  have hMod : (s^j%M)%M=s^j%M := (mod_eq_self_iff hM).mpr (degree_mod_lt _ hM)
  calc
    ((s^j%M)*s)%M=((s^j%M)*(s%M))%M := by
      simpa only [hMod] using Polynomial.mul_mod (s^j%M) s M
    _=(s^j*s)%M := (Polynomial.mul_mod (s^j) s M).symm
    _=s^(j+1)%M := by rw [pow_succ]

end NLABrentKungPowerTableAlgebra
