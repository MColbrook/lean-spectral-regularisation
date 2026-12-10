module

public import SpectralRegularisation.Implementation.FactorCoefficientGeometryWork

@[expose] public section

/-! Exact finite affine transport of padded coefficient arrays. -/
noncomputable section
set_option autoImplicit false
namespace NLAFactorAffineIdentity
open Polynomial NLAFactorCoefficientGeometry
open scoped BigOperators

theorem affineBack_natDegree_le (k : ℕ) (c r : ℂ) (p : ℂ[X]) :
    (affineBack k c r p).natDegree ≤ k := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
  exact (natDegree_C_mul_le _ _).trans (by simpa using hjk)

theorem affineBack_eq_scaled_comp (k : ℕ) (c r : ℂ) (hr : r≠0) (p : ℂ[X])
    (hp : p.natDegree ≤ k) :
    affineBack k c r p=C (r^k)*p.comp (C r⁻¹*(X-C c)) := by
  classical
  have hcomp : p.comp (C r⁻¹*(X-C c))=
      ∑ j∈Finset.range (k+1),C (p.coeff j)*(C r⁻¹*(X-C c))^j := by
    rw [comp_eq_sum_left]
    apply Polynomial.sum_eq_of_subset (p:=p) (fun j a=>C a*(C r⁻¹*(X-C c))^j) (by intro j;simp)
    intro j hj
    exact Finset.mem_range.mpr ((le_natDegree_of_ne_zero (mem_support_iff.mp hj)).trans_lt (by omega))
  rw [hcomp,Finset.mul_sum]
  unfold affineBack
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa using Finset.mem_range.mp hj
  have hcoef : p.coeff j*r^(k-j)=r^k*p.coeff j*(r⁻¹)^j := by
    rw [pow_sub₀ r hr hjk]
    simp only [div_eq_mul_inv,inv_pow]
    ring
  rw [hcoef,mul_pow,←map_pow]
  simp only [map_mul]
  ring

theorem affineBack_rootProduct {k : ℕ} (a : Fin k→ℂ) (c r : ℂ) (hr : r≠0) :
    affineBack k c r (∏ i,(X-C (a i)))=∏ i,(X-C (c+r*a i)) := by
  rw [affineBack_eq_scaled_comp k c r hr _ (rootProduct_natDegree_le a)]
  have hcomp : (∏ i : Fin k,(X-C (a i))).comp (C r⁻¹*(X-C c))=
      ∏ i : Fin k,(C r⁻¹*(X-C c)-C (a i)) := by simp [prod_comp]
  rw [hcomp]
  have hconst : C (r^k)=(∏ _i : Fin k,C r : ℂ[X]) := by simp [map_pow]
  rw [hconst,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  calc
    C r*(C r⁻¹*(X-C c)-C (a i))=
        C (r*r⁻¹)*(X-C c)-C (r*a i) := by simp only [map_mul];ring
    _=X-C (c+r*a i) := by simp [hr];ring

end NLAFactorAffineIdentity
end
