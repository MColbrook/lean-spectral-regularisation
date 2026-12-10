module

public import SpectralRegularisation.Implementation.QuotientPolynomialFoldCallerWork
public import SpectralRegularisation.Implementation.QuotientFFTCoefficientCodecWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialFoldSemantic
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientPolynomialFoldRoot NLAQuotientPolynomialFoldInvariant
open NLAQuotientFFTCoefficientCodec

theorem folded_class (L D source output : ℕ) (initial final : MachineState)
    (h : Result L D source output initial final) (A B : ℕ→ℕ→ℂ)
    (hProducts : ∀q,q<L → ∀i,i<2*D → readComplex initial.memory source (q*(2*D)+i)=
      ((prefixPolynomial D (A q))*(prefixPolynomial D (B q))).coeff i)
    (q : ℕ) (hq : q<L) :
    encoded D (fun i=>readComplex final.memory output (q*D+i))=encoded D (A q)*encoded D (B q) := by
  apply Eq.trans ?_ (product_fold D (A q) (B q))
  unfold encoded
  congr 1
  ext i
  rw [prefixPolynomial_coeff,prefixPolynomial_coeff]
  by_cases hi : i<D
  · rw [if_pos hi,if_pos hi,h.values q hq i hi]
    simp only [foldedValue,Nat.add_assoc]
    rw [hProducts q hq i (by omega),hProducts q hq (D+i) (by omega)]
  · simp [hi]

end NLAQuotientPolynomialFoldSemantic
