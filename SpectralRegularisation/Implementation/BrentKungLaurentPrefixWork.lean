module

public import SpectralRegularisation.Implementation.BrentKungLaurentAlgebraWork

@[expose] public section

noncomputable section
namespace NLABrentKungLaurentPrefix
open Polynomial NLANewtonReciprocal NLANewtonDivisionAlgebra NLABrentKungLaurentAlgebra
variable {K : Type*} [Field K]

theorem canonical_inverse_of_precision (n : ℕ) (f g : K[X]) (hf0 : f.coeff 0≠0)
    (hg : ReciprocalPrecision n f g) : truncate n g=inverseAt f n := by
  have hInv : X^n∣1-f*inverseAt f n := inverseAt_precision f n hf0
  have h := reciprocal_action n f g 1 (inverseAt f n) hg hInv
  simpa only [one_mul,truncate_eq_self n (inverseAt f n) (inverseAt_degree f n)] using h

theorem approximation_prefix (e : ℕ) (M : K[X]) (hM : M.Monic) :
    truncate (e+1) (inverseApprox M.reverse (Nat.clog 2 (e+1)))=inverseAt M.reverse (e+1) := by
  have hZero : M.reverse.coeff 0≠0 := by rw [monic_reverse_constant M hM];exact one_ne_zero
  apply canonical_inverse_of_precision (e+1) M.reverse _ hZero
  exact precision_weaken (e+1) (2^Nat.clog 2 (e+1)) _ _
    (Nat.le_pow_clog (by decide : 1<2) (e+1))
    (inverseApprox_precision M.reverse hZero (Nat.clog 2 (e+1)))

theorem coefficient_product_prefix (n : ℕ) (p f g : K[X]) (h : truncate n f=truncate n g)
    (i : ℕ) (hi : i<n) : (p*f).coeff i=(p*g).coeff i := by
  rw [←truncate_coeff_below n (p*f) i hi,←truncate_coeff_below n (p*g) i hi]
  rw [mul_comm p f,mul_comm p g,truncate_product_left n f p,truncate_product_left n g p,h]

theorem row_approximation_prefix (e : ℕ) (A M : K[X]) (hM : M.Monic) (i : ℕ) (hi : i<e) :
    (reflect (e-1) A*inverseApprox M.reverse (Nat.clog 2 (e+1))).coeff i=(laurentRow e A M).coeff i := by
  apply coefficient_product_prefix (e+1) (reflect (e-1) A) _ _ _ i (by omega)
  rw [approximation_prefix e M hM,
    truncate_eq_self (e+1) (inverseAt M.reverse (e+1)) (inverseAt_degree M.reverse (e+1))]

end NLABrentKungLaurentPrefix
