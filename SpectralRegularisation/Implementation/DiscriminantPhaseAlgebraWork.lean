module

public import SpectralRegularisation.Implementation.DiscriminantPhaseProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLADiscriminantPhaseAlgebra
open NLAPhaseWeightWords NLAPolynomialDegree NLAPhaseRadialCircleExecution

theorem coefficientPolynomial_of_words (memory : ℕ→ℝ) (base N : ℕ) (p : Polynomial ℂ)
    (hp : p.degree<(N:WithBot ℕ)) (hWords : ∀ i<N,readComplex memory base i=p.coeff i) :
    coefficientPolynomial memory base N=p := by
  apply Polynomial.ext
  intro i
  by_cases hi : i<N
  · exact (coefficientPolynomial_coeff memory base N i hi).trans (hWords i hi)
  · have hn : N ≤ i := by omega
    rw [(Polynomial.degree_lt_iff_coeff_zero _ N).mp (coefficientPolynomial_degree memory base N) i hn,
      (Polynomial.degree_lt_iff_coeff_zero _ N).mp hp i hn]

theorem readComplex_eq_of_prefix (memory later : ℕ→ℝ) (base N B i : ℕ)
    (hEnd : base+2*N ≤ B) (hi : i<N) (hPrefix : ∀ x<B,later x=memory x) :
    readComplex later base i=readComplex memory base i := by
  unfold readComplex
  rw [hPrefix (base+2*i) (by omega),hPrefix (base+2*i+1) (by omega)]

theorem discriminant_retention_of_scaled (p q g : Polynomial ℂ) (scale c z theta : ℂ) (r : ℝ)
    (hIdentity : ∀ t,(p-Polynomial.C t*q).discr=scale*g.eval t)
    (hTheta : theta=(r:ℂ)*z)
    (hRetain : ∀ w : ℂ,‖w‖=1 → (9/10:ℝ)*‖(radialPolynomial r g).eval w*Complex.exp ((-c)*w)‖ ≤
      ‖(radialPolynomial r g).eval z*Complex.exp ((-c)*z)‖) :
    ∀ w : ℂ,‖w‖=1 → (9/10:ℝ)*‖(p-Polynomial.C ((r:ℂ)*w)*q).discr*Complex.exp ((-c)*w)‖ ≤
      ‖(p-Polynomial.C theta*q).discr*Complex.exp ((-c)*z)‖ := by
  intro w hw
  have h:=hRetain w hw
  simp only [radialPolynomial_eq,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X] at h
  rw [hIdentity,hIdentity,hTheta]
  simp only [mul_assoc,norm_mul]
  have hs:=mul_le_mul_of_nonneg_left h (norm_nonneg scale)
  simpa only [norm_mul,mul_assoc,mul_left_comm,mul_comm] using hs

end NLADiscriminantPhaseAlgebra
