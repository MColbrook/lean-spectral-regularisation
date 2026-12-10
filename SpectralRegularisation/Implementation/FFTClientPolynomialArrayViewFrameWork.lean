module

/- Attributed source port of PolynomialArrayViewFrameWork; original pinned source SHA256 e4d983f435bb1e18b123639b5e2f8b9ae291a60470b3cf064ccd71b517a5b38a. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialWindowMatrixViewWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayViewFrame
open NLAFFTClientPolynomialCoefficientArrayView NLAFFTClientPolynomialWindowMatrixView

theorem readComplex_prefix (initial memory : ℕ → ℝ) (base index cap : ℕ)
    (hPrefix : ∀ z, z < cap → memory z=initial z) (hEnd : base+2*(index+1) ≤ cap) :
    NLAPolynomialDegree.readComplex memory base index=NLAPolynomialDegree.readComplex initial base index := by
  apply Complex.ext
  · exact hPrefix _ (by omega)
  · exact hPrefix _ (by omega)

theorem row_words (initial memory : ℕ → ℝ) (base count entry : ℕ)
    (hWords : ∀ k < count, NLAPolynomialDegree.readComplex memory base (entry*count+k)=
      NLAPolynomialDegree.readComplex initial base (entry*count+k)) :
    rowPolynomial memory base count entry=rowPolynomial initial base count entry := by
  unfold rowPolynomial
  congr 1
  funext i
  exact hWords i.val i.isLt

theorem row_prefix (initial memory : ℕ → ℝ) (base rows count entry cap : ℕ)
    (hPrefix : ∀ z, z < cap → memory z=initial z) (hSpan : base+2*(rows*count) ≤ cap)
    (hEntry : entry < rows) :
    rowPolynomial memory base count entry=rowPolynomial initial base count entry := by
  apply row_words initial memory base count entry
  intro k hk
  apply readComplex_prefix initial memory base (entry*count+k) cap hPrefix
  have hm:=Nat.mul_le_mul_right count (show entry+1 ≤ rows by omega)
  nlinarith only [hm,hk,hSpan]

theorem matrix_prefix (initial memory : ℕ → ℝ) (base order count i j cap : ℕ)
    (hPrefix : ∀ z, z < cap → memory z=initial z) (hSpan : base+2*((order*order)*count) ≤ cap)
    (hi : i < order) (hj : j < order) :
    matrixPolynomial memory base order count i j=matrixPolynomial initial base order count i j := by
  apply row_prefix initial memory base (order*order) count (i*order+j) cap hPrefix hSpan
  have hm:=Nat.mul_le_mul_right order (show i+1 ≤ order by omega)
  nlinarith only [hm,hj]

theorem padded_prefix (initial memory : ℕ → ℝ)
    (rows cols count rowStart colStart source i j cap : ℕ)
    (hPrefix : ∀ z, z < cap → memory z=initial z) (hSpan : source+2*((rows*cols)*count) ≤ cap) :
    paddedPolynomial memory rows cols count rowStart colStart source i j=
      paddedPolynomial initial rows cols count rowStart colStart source i j := by
  unfold paddedPolynomial
  split
  · rename_i h
    apply row_prefix initial memory source (rows*cols) count ((rowStart+i)*cols+(colStart+j)) cap hPrefix hSpan
    have hm:=Nat.mul_le_mul_right cols (show rowStart+i+1 ≤ rows by omega)
    nlinarith only [hm,h.2]
  · rfl

end NLAFFTClientPolynomialArrayViewFrame
