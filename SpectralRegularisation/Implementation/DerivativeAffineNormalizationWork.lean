module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic

@[expose] public section

/-! AI exact affine factor and degree transport for positive-radius disks. -/
noncomputable section
namespace NLADerivativeAffineNormalization
open scoped BigOperators
open Polynomial

theorem affine_natDegree (r c : ℂ) (hr : r≠0) :
    (Polynomial.C c+Polynomial.C r*Polynomial.X).natDegree=1 := by
  rw [add_comm,Polynomial.natDegree_add_C,Polynomial.natDegree_C_mul_X r hr]

theorem affine_comp_natDegree (p : Polynomial ℂ) (r c : ℂ) (hr : r≠0) :
    (p.comp (Polynomial.C c+Polynomial.C r*Polynomial.X)).natDegree=p.natDegree := by
  rw [Polynomial.natDegree_comp,affine_natDegree r c hr,mul_one]

theorem affine_comp_ne_zero (p : Polynomial ℂ) (hp : p≠0) (r c : ℂ) (hr : r≠0) :
    p.comp (Polynomial.C c+Polynomial.C r*Polynomial.X)≠0 := by
  intro hz
  rcases Polynomial.comp_eq_zero_iff.mp hz with h | ⟨h,hLinear⟩
  · exact hp h
  · have hdeg0 : (Polynomial.C c+Polynomial.C r*Polynomial.X).natDegree=0 := by
      rw [hLinear];simp
    rw [affine_natDegree r c hr] at hdeg0
    omega

theorem affine_linear_factor (a r c : ℂ) (hr : r≠0) :
    (Polynomial.X-Polynomial.C a).comp (Polynomial.C c+Polynomial.C r*Polynomial.X)=
      Polynomial.C r*(Polynomial.X-Polynomial.C ((a-c)/r)) := by
  have hscale : r*((a-c)/r)=a-c := by field_simp
  have hC : Polynomial.C r*Polynomial.C ((a-c)/r)=Polynomial.C (a-c) := by
    rw [← map_mul,hscale]
  simp only [Polynomial.sub_comp,Polynomial.X_comp,Polynomial.C_comp]
  rw [mul_sub,hC,map_sub]
  ring

theorem affine_product_factor {ι : Type*} (S : Finset ι) (a : ι → ℂ)
    (r c : ℂ) (hr : r≠0) :
    (∏ i ∈ S, (Polynomial.X-Polynomial.C (a i))).comp
      (Polynomial.C c+Polynomial.C r*Polynomial.X)=
      Polynomial.C (r^S.card)*∏ i ∈ S, (Polynomial.X-Polynomial.C ((a i-c)/r)) := by
  rw [Polynomial.prod_comp]
  simp_rw [affine_linear_factor _ r c hr]
  rw [Finset.prod_mul_distrib,Finset.prod_const,← map_pow]

theorem normalized_selected_factors_dvd (p : Polynomial ℂ) (l : ℕ)
    (a : Fin (l+1) → ℂ) (r c : ℂ) (hr : r≠0)
    (hDvd : (∏ i, (Polynomial.X-Polynomial.C (a i))) ∣ p) :
    (∏ i, (Polynomial.X-Polynomial.C ((a i-c)/r))) ∣
      p.comp (Polynomial.C c+Polynomial.C r*Polynomial.X) := by
  obtain ⟨s,hs⟩ := hDvd
  refine ⟨Polynomial.C (r^(l+1))*s.comp (Polynomial.C c+Polynomial.C r*Polynomial.X),?_⟩
  rw [hs,Polynomial.mul_comp,affine_product_factor _ _ r c hr]
  simp only [Finset.card_univ,Fintype.card_fin]
  ring

theorem normalized_root_norm_le_one (a c : ℂ) (R : ℝ) (hR : 0 < R)
    (ha : ‖a-c‖ ≤ R) : ‖(a-c)/(R:ℂ)‖ ≤ 1 := by
  rw [norm_div]
  have hrnorm : ‖(R:ℂ)‖=R := by simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  rw [hrnorm]
  exact (div_le_one hR).mpr ha

end NLADerivativeAffineNormalization
end
