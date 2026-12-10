module

/- Attributed higher-client port of BatchIdentityMinusMemoryWork; original guarded source
SHA256 f71888b01a980ebea5aecf477fb75cdd6904dfea92cf97490daff5da9b703af8. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusGeometryWork
public import SpectralRegularisation.Implementation.ReferenceCauchyPencilEntryRootWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusMemory
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAReferenceCauchyPencilEntry NLAFFTClientBatchIdentityMinusGeometry

theorem writer_other_entry (N k row col r c node T A : ℕ)
    (initial final : MachineState) (h : EntryPost N k row col A T initial final)
    (hrow : row < k) (hcol : col < k) (hr : r < k) (hc : c < k)
    (hne : r*k+c≠row*k+col) :
    readComplex final.memory T (matrixEntryIndex k r c node)=
      readComplex initial.memory T (matrixEntryIndex k r c node) := by
  have hRe : final.memory (T+2*matrixEntryIndex k r c node)=
      initial.memory (T+2*matrixEntryIndex k r c node) := by
    apply h.2.2.1
    intro j hj
    have hs:=entry_words_separate k row col r c j node T hrow hcol hr hc hne
    exact ⟨hs.1,hs.2.1⟩
  have hIm : final.memory (T+2*matrixEntryIndex k r c node+1)=
      initial.memory (T+2*matrixEntryIndex k r c node+1) := by
    apply h.2.2.1
    intro j hj
    have hs:=entry_words_separate k row col r c j node T hrow hcol hr hc hne
    exact ⟨hs.2.2.1,hs.2.2.2⟩
  apply Complex.ext
  · exact hRe
  · exact hIm

theorem writer_outside_table (N k row col T A : ℕ)
    (initial final : MachineState) (h : EntryPost N k row col A T initial final)
    (hr : row < k) (hc : col < k) :
    ∀x, x < T ∨ T+2*N*k*k≤x → final.memory x=initial.memory x := by
  intro x hx
  apply h.2.2.1
  intro j hj
  have hw:=matrix_word_end N k row col j T hr hc hj
  constructor <;> omega

theorem copier_table_entry (N k r c node T A : ℕ)
    (initial final : MachineState)
    (h : ∀x, x < A ∨ A+2*N≤x → final.memory x=initial.memory x)
    (hr : r < k) (hc : c < k) (hj : node < N)
    (hA : T+2*N*k*k≤A) :
    readComplex final.memory T (matrixEntryIndex k r c node)=
      readComplex initial.memory T (matrixEntryIndex k r c node) := by
  apply NLAOrdinaryRectangularProductWords.read_prefix _ _ A
  · intro x hx;exact h x (Or.inl hx)
  · exact (matrix_word_end N k r c node T hr hc hj).trans hA

theorem writer_source_word (N k row col node T A : ℕ)
    (initial final : MachineState) (h : EntryPost N k row col A T initial final)
    (hr : row < k) (hc : col < k) (hA : T+2*N*k*k≤A) :
    readComplex final.memory A node=readComplex initial.memory A node := by
  have hm : ∀x, A≤x → final.memory x=initial.memory x := by
    intro x hx
    apply writer_outside_table N k row col T A initial final h hr hc
    exact Or.inr (by omega)
  apply Complex.ext
  · exact hm (A+2*node) (by omega)
  · exact hm (A+2*node+1) (by omega)

end NLAFFTClientBatchIdentityMinusMemory
