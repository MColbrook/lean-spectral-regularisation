module

/- Attributed higher-client port of ReferenceCauchyPencilScalarEntryWordWork; original
guarded source SHA256 534f342bb470019e60578aecdb959e76deb6fef3506a8240af5807a62ef4cbe3.
Actual polynomial execution is retargeted to the proved quotient-FFT backend and fixed
radix32 layout; all runtime dimensions, input norms, source bounds and output/frame meanings
are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilScalarEntryCallsWork

@[expose] public section

/-! Local word/contract bridges for the actual gather and sparse scatter
composition. These intermediate premises are to be derived from the calls;
they are not a raw table/evaluation/trace input to the final controller. -/
noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilScalarEntry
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

theorem left_row_end (n k row left B : ℕ) (hRow : row<k) (hLeft : left+2*k*n≤B) :
    left+2*(row*n)+2*n≤B := by
  have h:=Nat.mul_le_mul_right (2*n) (show row+1≤k by omega)
  nlinarith only [h,hLeft]

theorem dead_buffer_in_old_scalar_frame (radix n B : ℕ)
    (hLower : B≤NLAFFTClientScalarCauchyEvaluationData.outputBase radix n B) :
    B+2*(n+1)≤NLAFFTClientScalarCauchyEvaluationData.finalEnd radix n B := by
  dsimp only [NLAFFTClientScalarCauchyEvaluationData.finalEnd,NLAFFTClientScalarCauchyEvaluationData.samples]
  omega

theorem sparse_roundtrip (N k row column values table buffer : ℕ)
    (initial first gathered final : MachineState)
    (hFirst : NLAReferenceCauchyPencilEntry.EntryPost N k row column values table initial first)
    (hCopy : ∀ j,j<N → readComplex gathered.memory buffer j=
      readComplex first.memory table (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j))
    (hSecond : NLAReferenceCauchyPencilEntry.EntryPost N k row column buffer table gathered final) :
    ∀ j,j<N → readComplex final.memory table (NLAReferenceCauchyPencilEntry.matrixEntryIndex k row column j)=
      readComplex initial.memory values j := by
  intro j hj
  rw [hSecond.2.1 j hj,hCopy j hj,hFirst.2.1 j hj]
  ring

end NLAFFTClientReferenceCauchyPencilScalarEntry
