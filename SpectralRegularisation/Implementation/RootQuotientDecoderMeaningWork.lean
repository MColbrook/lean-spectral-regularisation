module

public import SpectralRegularisation.Implementation.RootQuotientThreeTransformWork
public import SpectralRegularisation.Implementation.RootFFTOverlapCallerWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootQuotientProductBridge
open DeterministicSpectralRegularisation NLAToomWeightedAccumulate
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
open NLAQuotientFFTOverlap

def memoryBlocks (D source : ℕ) (memory : ℕ→ℝ) (t i : ℕ) : ℂ :=
  complexWord memory source (t*D+i)

theorem partialValue_eq_overlapDecoded (L b source : ℕ) (memory : ℕ→ℝ) (q j : ℕ) :
    NLARootFFTOverlapDecoder.partialValue L b source memory q j=
      overlapDecoded q b (2*b) (decodedBlocks L (L:ℂ)⁻¹ (memoryBlocks (2*b) source memory)) j := rfl

theorem decoderResult_product (ell m b source output : ℕ) (initial final : MachineState)
    (w : CoeffRing ℂ (2*b)) (a c : ℕ→ℂ)
    (left right first second products : ℕ→ℕ→ℂ) (hb : 0 < b)
    (hsize : 2*m=2^(ell+1))
    (h : TransformFacts ell m b w ((2^(ell+1):ℕ):ℂ)⁻¹ a c
      left right first second products (memoryBlocks (2*b) source initial.memory))
    (hr : NLARootFFTOverlapDecoder.Result (2^(ell+1)) b source output initial final) :
    ∀j,j < 2^(ell+1)*b → complexWord final.memory output j=
      ((prefixPolynomial (m*b) a)*(prefixPolynomial (m*b) c)).coeff j := by
  intro j hj
  rw [hr.values j hj,partialValue_eq_overlapDecoded]
  exact ordinary_product_coefficients ell m b w _ a c left right first second products
    (memoryBlocks (2*b) source initial.memory) hb hsize h j

theorem decoderProgram_product_correct (ell m b source output : ℕ) (s : MachineState)
    (hp : s.pc=0)
    (hi : NLARootFFTOverlapDecoder.InputData (2^(ell+1)) b source output s)
    (w : CoeffRing ℂ (2*b)) (a c : ℕ→ℂ)
    (left right first second products : ℕ→ℕ→ℂ) (hb : 0 < b)
    (hsize : 2*m=2^(ell+1))
    (h : TransformFacts ell m b w ((2^(ell+1):ℕ):ℂ)⁻¹ a c
      left right first second products (memoryBlocks (2*b) source s.memory)) :
    ∃ticks,∃f,execute NLARootFFTOverlapDecoder.decoderProgram ticks s=some f ∧
      Halted NLARootFFTOverlapDecoder.decoderProgram f ∧ f.pc=65 ∧
      ticks ≤ 100*2^(ell+1)*(b+1) ∧
      NLARootFFTOverlapDecoder.Result (2^(ell+1)) b source output s f ∧
      (∀j,j < 2^(ell+1)*b → complexWord f.memory output j=
        ((prefixPolynomial (m*b) a)*(prefixPolynomial (m*b) c)).coeff j) := by
  obtain ⟨ticks,f,he,hh,hpc,ht,hr⟩:=
    NLARootFFTOverlapDecoder.decoderProgram_correct (2^(ell+1)) b source output s hp hi
  exact ⟨ticks,f,he,hh,hpc,ht,hr,
    decoderResult_product ell m b source output s f w a c
      left right first second products hb hsize h hr⟩

end NLARootQuotientProductBridge
end
