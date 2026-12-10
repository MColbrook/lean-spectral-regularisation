module

public import SpectralRegularisation.Implementation.RootQuotientDecoderMeaningWork
public import SpectralRegularisation.Implementation.QuotientFFTRootWork
public import SpectralRegularisation.Implementation.QuotientProductBFSShapeWork
public import SpectralRegularisation.Implementation.RootPackedForwardMeaningWork

@[expose] public section

/-! Pure final-product meaning. Frozen FFT/decoder result records and finite
coefficient equalities describe already executed arrays. These lemmas supply
no execution, memory-frame, recursion or runtime premise/conclusion. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFinalProductMeaning
open scoped BigOperators
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAToomWeightedAccumulate
open NLAQuotientFFTPrincipalRoot NLAQuotientFFTCoefficientCodec
open NLAQuotientFFTBlockPacking NLAQuotientFFTOrthogonality
open NLAQuotientFFTInvariant NLAQuotientProductBFSShape
open NLARootQuotientProductBridge NLARootPackedForwardMeaning

def paddedCoefficients (m b : ℕ) (a : ℕ → ℂ) (q i : ℕ) : ℂ :=
  if q<m then (blockPolynomial b a q).coeff i else 0

theorem padded_coefficients_class (m b : ℕ) (a : ℕ → ℂ) (q : ℕ) :
    encoded (2*b) (paddedCoefficients m b a q)=
      if q<m then AdjoinRoot.mk (modulus ℂ (2*b)) (blockPolynomial b a q) else 0 := by
  by_cases hq : q<m
  · have ha : paddedCoefficients m b a q=(blockPolynomial b a q).coeff := by
      funext i
      simp [paddedCoefficients,hq]
    rw [ha,if_pos hq]
    unfold encoded
    congr 1
    apply prefixPolynomial_recover
    exact (prefixPolynomial_degree b _).trans_le (by
      exact_mod_cast (show b ≤ 2*b by omega))
  · have ha : paddedCoefficients m b a q=(fun _ => 0) := by
      funext i
      simp [paddedCoefficients,hq]
    rw [ha,if_neg hq]
    simp [encoded,prefixPolynomial]

theorem transform_padded_coefficients (ell m b step source : ℕ)
    (memory : ℕ → ℝ) (q : ℕ) :
    transform (2^(ell+1)) ((quotientRoot ℂ (2*b))^step)
      (fun r => encoded (2*b) (paddedCoefficients m b (readComplex memory source) r)) q
      = transform (2^(ell+1)) ((quotientRoot ℂ (2*b))^step)
          (paddedClasses m b source memory) q := by
  unfold transform
  apply Finset.sum_congr rfl
  intro r hr
  dsimp only
  rw [padded_coefficients_class]
  rfl

theorem fft_product_coefficients (ell m b step leftSource rightSource firstBase secondBase
    productBase fftArena output : ℕ) (original basis : ℕ → ℝ)
    (productState fftInitial fft decoderInitial final : MachineState)
    (hb : 0 < b) (hsize : 2*m=2^(ell+1))
    (hroot : ((quotientRoot ℂ (2*b))^step)^(2^ell)= -1)
    (hfirst : ∀ q, q < 2^(ell+1) →
      encoded (2*b) (memoryBlocks (2*b) firstBase basis q)=
        transform (2^(ell+1)) ((quotientRoot ℂ (2*b))^step)
          (paddedClasses m b leftSource original) q)
    (hsecond : ∀ q, q < 2^(ell+1) →
      encoded (2*b) (memoryBlocks (2*b) secondBase basis q)=
        transform (2^(ell+1)) ((quotientRoot ℂ (2*b))^step)
          (paddedClasses m b rightSource original) q)
    (hproducts : ∀ q, q < 2^(ell+1) →
      encoded (2*b) (memoryBlocks (2*b) productBase productState.memory q)=
        encoded (2*b) (memoryBlocks (2*b) firstBase basis q)*
          encoded (2*b) (memoryBlocks (2*b) secondBase basis q))
    (hFFT : NLAQuotientFFTRoot.Result (ell+1) (2*b) step productBase fftArena fftInitial fft)
    (hFFTMemory : fftInitial.memory=productState.memory)
    (hDecoder : NLARootFFTOverlapDecoder.Result (2^(ell+1)) b (fft.indices 15)
      output decoderInitial final)
    (hDecoderMemory : decoderInitial.memory=fft.memory) :
    ∀ j, j < 2^(ell+1)*b →
      complexWord final.memory output j=
        ((prefixPolynomial (m*b) (readComplex original leftSource))*
          (prefixPolynomial (m*b) (readComplex original rightSource))).coeff j := by
  have hL : 0 < 2^(ell+1) := pow_pos (by decide) _
  have facts : TransformFacts ell m b ((quotientRoot ℂ (2*b))^step)
      ((2^(ell+1):ℕ):ℂ)⁻¹ (readComplex original leftSource) (readComplex original rightSource)
      (paddedCoefficients m b (readComplex original leftSource))
      (paddedCoefficients m b (readComplex original rightSource))
      (memoryBlocks (2*b) firstBase basis) (memoryBlocks (2*b) secondBase basis)
      (memoryBlocks (2*b) productBase productState.memory)
      (memoryBlocks (2*b) (fft.indices 15) decoderInitial.memory) := by
    refine ⟨hsize.le,hroot,complex_inverse_scale _ _ hL,?_,?_,?_,?_,hproducts,?_⟩
    · intro q hq
      exact padded_coefficients_class m b _ q
    · intro q hq
      exact padded_coefficients_class m b _ q
    · intro q hq
      rw [transform_padded_coefficients]
      exact hfirst q hq
    · intro q hq
      rw [transform_padded_coefficients]
      exact hsecond q hq
    · intro q hq
      have hv := hFFT.values q hq
      rw [hFFTMemory] at hv
      rw [hDecoderMemory]
      try dsimp only [memoryBlocks,coefficientClasses] at hv ⊢
      exact hv
  exact decoderResult_product ell m b (fft.indices 15) output decoderInitial final
    ((quotientRoot ℂ (2*b))^step) _ _ _ _ _ _ _ hb hsize facts hDecoder

theorem shaped_fft_product_coefficients (h leftSource rightSource firstBase secondBase
    productBase fftArena output : ℕ) (original basis : ℕ → ℝ)
    (productState fftInitial fft decoderInitial final : MachineState)
    (hfirst : ∀ q, q < transformLength h →
      encoded (coefficientDim h) (memoryBlocks (coefficientDim h) firstBase basis q)=
        transform (transformLength h) ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h))
          (paddedClasses (blockCount h) (blockWidth h) leftSource original) q)
    (hsecond : ∀ q, q < transformLength h →
      encoded (coefficientDim h) (memoryBlocks (coefficientDim h) secondBase basis q)=
        transform (transformLength h) ((quotientRoot ℂ (coefficientDim h))^(runtimeStep h))
          (paddedClasses (blockCount h) (blockWidth h) rightSource original) q)
    (hproducts : ∀ q, q < transformLength h →
      encoded (coefficientDim h) (memoryBlocks (coefficientDim h) productBase productState.memory q)=
        encoded (coefficientDim h) (memoryBlocks (coefficientDim h) firstBase basis q)*
          encoded (coefficientDim h) (memoryBlocks (coefficientDim h) secondBase basis q))
    (hFFT : NLAQuotientFFTRoot.Result (h/2+1) (coefficientDim h) (runtimeStep h)
      productBase fftArena fftInitial fft)
    (hFFTMemory : fftInitial.memory=productState.memory)
    (hDecoder : NLARootFFTOverlapDecoder.Result (transformLength h) (blockWidth h)
      (fft.indices 15) output decoderInitial final)
    (hDecoderMemory : decoderInitial.memory=fft.memory) :
    ∀ j, j < 2*2^h →
      complexWord final.memory output j=
        ((prefixPolynomial (2^h) (readComplex original leftSource))*
          (prefixPolynomial (2^h) (readComplex original rightSource))).coeff j := by
  have hsize : 2*blockCount h=2^(h/2+1) := (transformLength_eq h)
  rw [transformLength_eq h] at hfirst hsecond hproducts hDecoder
  have hg := fft_product_coefficients (h/2) (blockCount h) (blockWidth h) (runtimeStep h)
    leftSource rightSource firstBase secondBase productBase fftArena output original basis
    productState fftInitial fft decoderInitial final (shape_positive h).2.1 hsize
    (half_root h) hfirst hsecond hproducts hFFT hFFTMemory hDecoder hDecoderMemory
  have hvolume : 2^(h/2+1)*blockWidth h=2*2^h := by
    rw [←hsize]
    calc
      _ = 2*(blockCount h*blockWidth h) := by ring
      _ = _ := by rw [capacity_factorization h]
  rw [hvolume,capacity_factorization h] at hg
  exact hg

end NLARootFinalProductMeaning
end
