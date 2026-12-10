module

public import SpectralRegularisation.Implementation.BrentKungTraceExponentialAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialPrefixIntegralWork

@[expose] public section

noncomputable section
namespace NLABrentKungTraceIntegralAlgebra
open Polynomial PowerSeries NLABrentKungTraceExponentialAlgebra
  NLABrentKungTraceFunctional NLAPolynomialPrefixIntegral

def traceTail (e : ℕ) (M p : Polynomial ℂ) : Polynomial ℂ :=
  PowerSeries.trunc e (PowerSeries.mk fun i => traceFunctional M (p^(i+1)))

theorem traceTail_coeff (e i : ℕ) (M p : Polynomial ℂ) (hi : i<e) :
    (traceTail e M p).coeff i=traceFunctional M (p^(i+1)) := by
  simp [traceTail,PowerSeries.coeff_trunc,hi]

theorem tracePrefix_eq_negative_integral (e : ℕ) (M p : Polynomial ℂ) :
    tracePrefix e M p= -integratePrefix e (traceTail e M p) := by
  ext i
  cases i with
  | zero => simp [tracePrefix_constant,NLAPolynomialPrefixIntegral.coeff_zero]
  | succ i =>
    rw [Polynomial.coeff_neg,NLAPolynomialPrefixIntegral.coeff_succ]
    by_cases hi : i<e
    · have hNext : i+1<e+1 := by omega
      simp [tracePrefix,PowerSeries.coeff_trunc,traceSeries,hi,hNext,
        traceTail_coeff e i M p hi,neg_div]
    · have hNext : ¬i+1<e+1 := by omega
      simp [tracePrefix,PowerSeries.coeff_trunc,hi,hNext]

theorem tracePrefix_degree (e : ℕ) (M p : Polynomial ℂ) :
    (tracePrefix e M p).degree<((e+1:ℕ):WithBot ℕ) := by
  rw [tracePrefix_eq_negative_integral,Polynomial.degree_neg]
  exact integratePrefix_degree e _

end NLABrentKungTraceIntegralAlgebra
