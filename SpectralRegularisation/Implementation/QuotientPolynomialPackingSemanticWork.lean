module

public import SpectralRegularisation.Implementation.QuotientPolynomialPackingCallerWork
public import SpectralRegularisation.Implementation.QuotientFFTBlockPackingWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientPolynomialPackingSemantic
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAQuotientPolynomialPackingRoot NLAQuotientFFTPrincipalRoot
open NLAQuotientFFTCoefficientCodec NLAQuotientFFTBlockPacking

theorem packed_polynomial (m b source output : ℕ) (initial final : MachineState)
    (h : Result m b source output initial final) (r : ℕ) (hr : r<2*m) :
    prefixPolynomial (2*b) (fun i=>readComplex final.memory output (r*(2*b)+i))=
      if r<m then blockPolynomial b (readComplex initial.memory source) r else 0 := by
  ext i
  rw [prefixPolynomial_coeff]
  by_cases hi : i<2*b
  · rw [if_pos hi,h.values r hr i hi]
    by_cases hrm : r<m <;> simp [hrm,blockPolynomial,prefixPolynomial_coeff]
  · have hib : ¬i<b := by omega
    rw [if_neg hi]
    by_cases hrm : r<m <;> simp [hrm,blockPolynomial,prefixPolynomial_coeff,hib]

theorem packed_class (m b source output : ℕ) (initial final : MachineState)
    (h : Result m b source output initial final) (r : ℕ) (hr : r<2*m) :
    encoded (2*b) (fun i=>readComplex final.memory output (r*(2*b)+i))=
      if r<m then AdjoinRoot.mk (modulus ℂ (2*b))
        (blockPolynomial b (readComplex initial.memory source) r) else 0 := by
  unfold encoded
  rw [packed_polynomial m b source output initial final h r hr]
  split_ifs <;> simp

end NLAQuotientPolynomialPackingSemantic
