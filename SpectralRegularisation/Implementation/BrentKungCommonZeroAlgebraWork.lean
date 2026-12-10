module

public import SpectralRegularisation.Implementation.BrentKungRawSaturationAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungCommonZeroAlgebra
open Polynomial NLABrentKungRawSaturationAlgebra NLABrentKungRawPowerGeometry

def commonGcd (D f : Polynomial ℂ) : Polynomial ℂ := gcd D (f%D)

theorem commonGcd_ne_zero (D f : Polynomial ℂ) (hD : D≠0) : commonGcd D f≠0 := by
  intro h
  have hd : commonGcd D f ∣ D := gcd_dvd_left _ _
  rw [h,zero_dvd_iff] at hd
  exact hD hd

theorem commonGcd_monic (D f : Polynomial ℂ) (hD : D≠0) : (commonGcd D f).Monic := by
  simpa only [commonGcd,normalize_gcd] using monic_normalize (commonGcd_ne_zero D f hD)

theorem commonGcd_isRoot_iff (D f : Polynomial ℂ) (z : ℂ) :
    (commonGcd D f).IsRoot z ↔ D.IsRoot z ∧ f.IsRoot z := by
  constructor
  · intro hz
    have hZero : (commonGcd D f).eval z=0 := hz
    have hD : D.IsRoot z := by
      obtain ⟨q,hq⟩:=gcd_dvd_left D (f%D)
      change D.eval z=0
      rw [hq,eval_mul]
      exact mul_eq_zero.mpr (Or.inl hZero)
    have hR : (f%D).eval z=0 := by
      obtain ⟨q,hq⟩:=gcd_dvd_right D (f%D)
      rw [hq,eval_mul]
      exact mul_eq_zero.mpr (Or.inl hZero)
    have hDz : D.eval z=0 := hD
    rw [EuclideanDomain.mod_eq_sub_mul_div,eval_sub,eval_mul,hDz,zero_mul,sub_zero] at hR
    exact ⟨hD,hR⟩
  · rintro ⟨hD,hF⟩
    have hDz : D.eval z=0 := hD
    have hFz : f.eval z=0 := hF
    have hR : (f%D).IsRoot z := by
      change (f%D).eval z=0
      rw [EuclideanDomain.mod_eq_sub_mul_div,eval_sub,eval_mul,hDz,zero_mul,sub_zero,hFz]
    exact dvd_iff_isRoot.mp (dvd_gcd (dvd_iff_isRoot.mpr hD) (dvd_iff_isRoot.mpr hR))

theorem commonGcd_positive_iff (D f : Polynomial ℂ) (hD : D≠0) :
    0 < (commonGcd D f).natDegree ↔ ∃ z,D.IsRoot z ∧ f.IsRoot z := by
  have hG:=commonGcd_ne_zero D f hD
  constructor
  · intro h
    have hDegree : 0 < (commonGcd D f).degree := by
      rw [degree_eq_natDegree hG]
      exact_mod_cast h
    obtain ⟨z,hz⟩:=Complex.exists_root hDegree
    exact ⟨z,(commonGcd_isRoot_iff D f z).mp hz⟩
  · rintro ⟨z,hD,hF⟩
    have hDegree:=degree_pos_of_root hG ((commonGcd_isRoot_iff D f z).mpr ⟨hD,hF⟩)
    rw [degree_eq_natDegree hG] at hDegree
    exact_mod_cast hDegree

theorem normalizedModulus_isRoot_iff (W : Polynomial ℂ) (hW : W≠0) (z : ℂ) :
    (normalizedModulus W).IsRoot z ↔ W.IsRoot z := by
  have hPoly : normalizedModulus W=C (W.leadingCoeff⁻¹)*W := by
    ext i
    simp only [normalizedModulus,NLAComplexPolynomialScale.scaledPolynomial_coeff,coeff_C_mul,div_eq_mul_inv]
    ring
  have hLc : W.leadingCoeff⁻¹≠0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hW)
  change (normalizedModulus W).eval z=0 ↔ W.eval z=0
  rw [hPoly,eval_mul,eval_C]
  exact mul_eq_zero_iff_left hLc

/-- The gcd degree test concerns the original three inputs, including repeated
root occurrences and zero f or v; no root list is supplied to the computation. -/
theorem removed_common_zero_iff (W f v : Polynomial ℂ) (hW : W≠0) :
    0 < (commonGcd (computedDivisor W v) f).natDegree ↔
      ∃ z,W.IsRoot z ∧ f.IsRoot z ∧ v.IsRoot z := by
  rw [commonGcd_positive_iff _ _ (computedDivisor_monic W v hW).ne_zero]
  constructor
  · rintro ⟨z,hD,hF⟩
    rw [computedDivisor_eq W v hW] at hD
    have hRoots:=NLABrentKungSaturation.saturationDivisor_isRoot_iff (normalizedModulus W) v z |>.mp hD
    exact ⟨z,(normalizedModulus_isRoot_iff W hW z).mp hRoots.1,hF,hRoots.2⟩
  · rintro ⟨z,hWz,hF,hV⟩
    refine ⟨z,?_,hF⟩
    rw [computedDivisor_eq W v hW]
    exact (NLABrentKungSaturation.saturationDivisor_isRoot_iff (normalizedModulus W) v z).mpr
      ⟨(normalizedModulus_isRoot_iff W hW z).mpr hWz,hV⟩

end NLABrentKungCommonZeroAlgebra
end
