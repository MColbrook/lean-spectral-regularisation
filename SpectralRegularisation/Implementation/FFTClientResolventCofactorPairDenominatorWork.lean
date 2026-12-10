module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventCofactorPairDenominatorWork; original source SHA256
095bc1f3e291bee7acaded79650af834769881dee99ef4a8cbb0d3c1fcc08ef0. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventCofactorPairWordFramesWork
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductAlgebraWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventCofactorPairDenominator
open Polynomial NLAPolynomialDegree NLAFFTClientResolventQueryCofactorFrames
open NLAPolynomialInterpolationAlgebra

theorem pointProduct_congr_prefix (n lambda bound : ℕ) (memory original : ℕ→ℝ)
    (hl : lambda+2*n ≤ bound) (hm : ∀x,x<bound → memory x=original x) :
    pointProduct n (readComplex memory lambda)=pointProduct n (readComplex original lambda) := by
  rw [pointProduct_eq,pointProduct_eq]
  apply Finset.prod_congr rfl
  intro i hi
  rw [readComplex_before memory original lambda n bound i hl (Finset.mem_range.mp hi) hm]

theorem value_congr_prefix (n count lambda queries node bound : ℕ) (memory original : ℕ→ℝ)
    (hn : node<count) (hl : lambda+2*n ≤ bound) (hq : queries+2*count ≤ bound)
    (hm : ∀x,x<bound → memory x=original x) :
    (pointProduct n (readComplex memory lambda)).eval (readComplex memory queries node)=
      (pointProduct n (readComplex original lambda)).eval (readComplex original queries node) := by
  rw [pointProduct_congr_prefix n lambda bound memory original hl hm,
    readComplex_before memory original queries count bound node hq hn hm]

theorem value_ne_zero (n count lambda queries node : ℕ) (memory : ℕ→ℝ) (hn : node<count)
    (hAway : ∀j,j<count → ∀i,i<n → readComplex memory queries j≠readComplex memory lambda i) :
    (pointProduct n (readComplex memory lambda)).eval (readComplex memory queries node)≠0 := by
  rw [pointProduct_eq,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  simp only [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  exact sub_ne_zero.mpr (hAway node hn i (Finset.mem_range.mp hi))

end NLAFFTClientResolventCofactorPairDenominator
