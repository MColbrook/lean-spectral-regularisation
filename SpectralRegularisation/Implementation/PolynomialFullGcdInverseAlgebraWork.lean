module

public import SpectralRegularisation.Implementation.PolynomialFullGcdMonicAlgebraWork
public import Mathlib.RingTheory.Coprime.Basic

@[expose] public section

/-! The actually computed normalized Bezout row is an inverse in the coprime
case. Remainder cropping preserves that congruence, also for constant f. -/
noncomputable section
namespace NLAPolynomialFullGcdInverseAlgebra
open Polynomial NLAPolynomialHalfGcdAlgebra NLAComplexPolynomialScale
open NLAPolynomialFullGcdMonicAlgebra

theorem coprime_gcd_eq_one (f g : Polynomial ℂ) (hf : f≠0) (hfg : IsCoprime f g) : gcd f g=1 := by
  have hm : (gcd f g).Monic := by
    rw [←completed_monic_eq_gcd f g hf]
    exact scaledPolynomial_monic _ (NLAPolynomialHalfGcdLeading.partial_first_ne_zero 0 f g hf)
  exact hm.eq_one_of_isUnit (hfg.isUnit_of_dvd' (gcd_dvd_left f g) (gcd_dvd_right f g))

theorem inverse_of_bezout (f g a b : Polynomial ℂ) (h : a*f+b*g=1) : f∣g*b-1 := by
  refine ⟨-a,?_⟩
  linear_combination h

theorem cropped_inverse_of_bezout (f g a b : Polynomial ℂ) (h : a*f+b*g=1) :
    f∣g*(b%f)-1 := by
  refine ⟨-a-g*(b/f),?_⟩
  rw [EuclideanDomain.mod_eq_sub_mul_div]
  linear_combination h

theorem cropped_inverse_degree (f b : Polynomial ℂ) (hf : f≠0) : (b%f).degree<f.degree :=
  Polynomial.degree_mod_lt b hf

theorem computed_inverse (f g : Polynomial ℂ) (hf : f≠0) (hfg : IsCoprime f g) :
    let T:=partialTransform 0 f g
    let c:=(act T f g).1.leadingCoeff
    f∣g*scaledPolynomial T.b c-1 ∧
      f∣g*((scaledPolynomial T.b c)%f)-1 ∧
      ((scaledPolynomial T.b c)%f).degree<f.degree := by
  dsimp only
  have hb:=completed_bezout f g hf
  rw [coprime_gcd_eq_one f g hf hfg] at hb
  exact ⟨inverse_of_bezout _ _ _ _ hb,cropped_inverse_of_bezout _ _ _ _ hb,cropped_inverse_degree _ _ hf⟩

end NLAPolynomialFullGcdInverseAlgebra
end
