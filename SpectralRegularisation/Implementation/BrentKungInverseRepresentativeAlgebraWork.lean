module

public import SpectralRegularisation.Implementation.BrentKungInverseRepresentativeSetupWork

@[expose] public section

noncomputable section
namespace NLABrentKungInverseRepresentativeAlgebra
open Polynomial
variable {K : Type*} [Field K]

theorem reduced_coprime (M v : K[X]) (h : IsCoprime M v) : IsCoprime M (v%M) := by
  obtain ⟨a,b,h⟩:=h
  refine ⟨a+b*(v/M),b,?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  calc
    (a+b*(v/M))*M+b*(v-M*(v/M))=a*M+b*v := by ring
    _=1 := h

theorem remainder_support (e : ℕ) (M v : K[X]) (hM : M.Monic) (hDegree : M.natDegree=e) :
    (v%M).degree < (e : WithBot ℕ) := by
  have h:=degree_mod_lt v hM.ne_zero
  rwa [degree_eq_natDegree hM.ne_zero,hDegree] at h

theorem remainder_order (e : ℕ) (M v : K[X]) (hM : M.Monic) (hDegree : M.natDegree=e) :
    (v%M).natDegree ≤ M.natDegree := by
  by_cases hr : v%M=0
  · simp [hr]
  · have h:=remainder_support e M v hM hDegree
    rw [degree_eq_natDegree hr] at h
    have hn : (v%M).natDegree<e := by exact_mod_cast h
    omega

theorem modulus_support (e : ℕ) (M : K[X]) (hM : M.Monic) (hDegree : M.natDegree=e) :
    M.degree < ((e+1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree hM.ne_zero,hDegree]
  exact_mod_cast Nat.lt_succ_self e

theorem lift_inverse (M v B : K[X]) (h : M∣(v%M)*B-1) : M∣v*B-1 := by
  obtain ⟨q,hq⟩:=h
  refine ⟨q+(v/M)*B,?_⟩
  calc
    v*B-1=((v-M*(v/M))*B-1)+M*((v/M)*B) := by ring
    _=M*q+M*((v/M)*B) := by rw [←EuclideanDomain.mod_eq_sub_mul_div,hq]
    _=M*(q+(v/M)*B) := by ring

end NLABrentKungInverseRepresentativeAlgebra
end
