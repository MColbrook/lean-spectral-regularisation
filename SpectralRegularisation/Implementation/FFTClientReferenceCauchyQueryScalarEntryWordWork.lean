module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryScalarEntryWordWork; original source SHA256
2f05099483fb7030b2a8b9b1189e1d0ddfababfffe5af65db32dd6a4c52b03dc. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryScalarEntryCallsWork

@[expose] public section

/-! Local word/contract bridges for the actual gather and sparse scatter
composition. These intermediate premises are to be derived from the calls;
they are not a raw table/evaluation/trace input to the final controller. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryScalarEntry
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem copied_complex (initial memory : ℕ→ℝ) (rows cols ss ds source output row col : ℕ)
    (h : NLAStridedRowCopyData.Copied initial memory ss ds source output rows cols)
    (hr : row<rows) (hc : col<cols) :
    readComplex memory output (row*ds+col)=readComplex initial source (row*ss+col) := by
  have hRe:=h row hr (2*col) (by omega)
  have hIm:=h row hr (2*col+1) (by omega)
  apply Complex.ext
  · change memory (output+2*(row*ds+col))=initial (source+2*(row*ss+col))
    convert hRe using 1 <;> congr 1 <;> ring
  · change memory (output+2*(row*ds+col)+1)=initial (source+2*(row*ss+col)+1)
    convert hIm using 1 <;> congr 1 <;> ring

theorem complex_source_shift (memory : ℕ→ℝ) (base offset index : ℕ) :
    readComplex memory (base+2*offset) index=readComplex memory base (offset+index) := by
  apply Complex.ext <;> simp only [readComplex] <;> congr 1 <;> ring

theorem left_row_end (n k r row left B : ℕ) (hRow : row<k) (hLeft : left+2*k*n≤B) :
    left+2*(row*n)+2*n≤B := by
  have h:=Nat.mul_le_mul_right (2*n) (show row+1≤k by omega)
  nlinarith only [h,hLeft]

theorem dead_buffer_in_old_scalar_frame (radix n r B : ℕ)
    (hLower : B≤NLAFFTClientScalarCauchyQueryData.outputBase radix n r B) :
    B+2*r≤NLAFFTClientScalarCauchyQueryData.finalEnd radix n r B := by
  unfold NLAFFTClientScalarCauchyQueryData.finalEnd
  omega

end NLAFFTClientReferenceCauchyQueryScalarEntry
