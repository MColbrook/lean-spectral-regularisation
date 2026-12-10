module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterRootWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicResultExecutionWork

@[expose] public section

/-! The actual completed Euclidean transform yields the normalized gcd and
its two normalized Bezout coefficients. No chosen Bezout witness is used. -/
noncomputable section
namespace NLAPolynomialFullGcdMonicAlgebra
open Polynomial NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale

theorem completed_second_zero (f g : Polynomial ℂ) : (act (partialTransform 0 f g) f g).2=0 := by
  rcases partialTransform_stops 0 f g with h|h
  · exact h
  · omega

theorem completed_common_divisors (f g h : Polynomial ℂ) :
    (h∣f ∧ h∣g) ↔ h∣(act (partialTransform 0 f g) f g).1 := by
  simpa only [completed_second_zero,dvd_zero,and_true] using partialTransform_common_divisors 0 f g h

theorem scaled_divides_original (p : Polynomial ℂ) (c : ℂ) (hc : c≠0) :
    scaledPolynomial p c∣p := by
  refine ⟨Polynomial.C c,?_⟩
  change p=Polynomial.C c⁻¹*p*Polynomial.C c
  calc
    p=Polynomial.C (c⁻¹*c)*p := by simp [hc]
    _=Polynomial.C c⁻¹*p*Polynomial.C c := by rw [Polynomial.C_mul];ring

theorem original_divides_scaled (p : Polynomial ℂ) (c : ℂ) : p∣scaledPolynomial p c := by
  exact ⟨Polynomial.C c⁻¹,mul_comm _ _⟩

theorem completed_monic_eq_gcd (f g : Polynomial ℂ) (hf : f≠0) :
    scaledPolynomial (act (partialTransform 0 f g) f g).1
      (act (partialTransform 0 f g) f g).1.leadingCoeff=gcd f g := by
  let Cpoly:=(act (partialTransform 0 f g) f g).1
  have hC : Cpoly≠0:=NLAPolynomialHalfGcdLeading.partial_first_ne_zero 0 f g hf
  have hc : Cpoly.leadingCoeff≠0:=Polynomial.leadingCoeff_ne_zero.mpr hC
  have hCf : Cpoly∣f ∧ Cpoly∣g:=(completed_common_divisors f g Cpoly).mpr dvd_rfl
  have hG : (gcd f g).Monic := by
    simpa only [normalize_gcd] using Polynomial.monic_normalize (gcd_ne_zero_of_left hf : gcd f g≠0)
  apply Polynomial.eq_of_monic_of_associated (scaledPolynomial_monic Cpoly hC) hG
  apply associated_of_dvd_dvd
  · exact dvd_gcd ((scaled_divides_original Cpoly Cpoly.leadingCoeff hc).trans hCf.1)
      ((scaled_divides_original Cpoly Cpoly.leadingCoeff hc).trans hCf.2)
  · exact ((completed_common_divisors f g (gcd f g)).mp ⟨gcd_dvd_left f g,gcd_dvd_right f g⟩).trans
      (original_divides_scaled Cpoly Cpoly.leadingCoeff)

theorem completed_degree_eq_gcd (f g : Polynomial ℂ) (hf : f≠0) :
    (act (partialTransform 0 f g) f g).1.natDegree=(gcd f g).natDegree := by
  have hc : (act (partialTransform 0 f g) f g).1.leadingCoeff≠0 :=
    Polynomial.leadingCoeff_ne_zero.mpr (NLAPolynomialHalfGcdLeading.partial_first_ne_zero 0 f g hf)
  rw [←completed_monic_eq_gcd f g hf,scaledPolynomial,
    Polynomial.natDegree_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (inv_ne_zero hc))]

theorem completed_bezout (f g : Polynomial ℂ) (hf : f≠0) :
    let T:=partialTransform 0 f g
    let c:=(act T f g).1.leadingCoeff
    scaledPolynomial T.a c*f+scaledPolynomial T.b c*g=gcd f g := by
  dsimp only
  rw [←completed_monic_eq_gcd f g hf]
  simp only [scaledPolynomial,act]
  ring

end NLAPolynomialFullGcdMonicAlgebra
end
