module

/- Attributed higher-client port of BatchIdentityMinusGeometryWork; original guarded source
SHA256 b0c537509bc339b0a5374786529433b40a78daf4f95b69baed12c9f5244a2bcf. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilTableMemoryWork
public import SpectralRegularisation.Implementation.OrdinaryRectangularProductWordsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusGeometry
open NLAPolynomialDegree
open NLAReferenceCauchyPencilEntry NLAFFTClientReferenceCauchyPencilTableMemory

theorem rank_separate (M p q a b : ℕ) (hp : p < M) (hq : q < M) (hne : p≠q) :
    a*M+p≠b*M+q := by
  intro he
  have h:=congrArg (fun x=>x%M) he
  have hEq : p=q := by
    simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt hp,Nat.mod_eq_of_lt hq] using h
  exact hne hEq

theorem entry_words_separate (k row col r c node otherNode T : ℕ)
    (hrow : row < k) (hcol : col < k) (hr : r < k) (hc : c < k)
    (hne : r*k+c≠row*k+col) :
    T+2*matrixEntryIndex k r c otherNode≠T+2*matrixEntryIndex k row col node ∧
    T+2*matrixEntryIndex k r c otherNode≠T+2*matrixEntryIndex k row col node+1 ∧
    T+2*matrixEntryIndex k r c otherNode+1≠T+2*matrixEntryIndex k row col node ∧
    T+2*matrixEntryIndex k r c otherNode+1≠T+2*matrixEntryIndex k row col node+1 := by
  have hIndex : matrixEntryIndex k r c otherNode≠matrixEntryIndex k row col node := by
    rw [flat_entry,flat_entry]
    exact rank_separate (k*k) (r*k+c) (row*k+col) otherNode node
      (rank_lt k r c hr hc) (rank_lt k row col hrow hcol) hne
  omega

theorem matrix_word_end (N k row col node T : ℕ)
    (hr : row < k) (hc : col < k) (hj : node < N) :
    T+2*matrixEntryIndex k row col node+2≤T+2*N*k*k := by
  have h:=NLAOrdinaryRectangularProductWords.right_end T (k*k) N node (row*k+col)
    hj (rank_lt k row col hr hc)
  simpa [flat_entry,Nat.mul_assoc] using h

theorem gather_separate (N k row col T A : ℕ)
    (hr : row < k) (hc : col < k) (hA : T+2*(N+1)*k*k≤A) :
    (T+2*(row*k+col))+N*(2*(k*k))≤A := by
  have hRank : row*k+col≤k*k := (rank_lt k row col hr hc).le
  calc
    (T+2*(row*k+col))+N*(2*(k*k))≤T+2*(k*k)+N*(2*(k*k)) := by omega
    _=T+2*(N+1)*k*k := by ring
    _≤A:=hA

theorem table_before_scratch (N k T A : ℕ) (hA : T+2*(N+1)*k*k≤A) :
    T+2*N*k*k≤A := by nlinarith

theorem stride_positive (k row : ℕ) (hr : row < k) : 1≤k*k := by
  have hk : 0 < k := by omega
  nlinarith

theorem gathered_word (memory : ℕ→ℝ) (k row col node T : ℕ) :
    readComplex memory (T+2*(row*k+col)) (node*(k*k))=
      readComplex memory T (matrixEntryIndex k row col node) := by
  rw [NLAOrdinaryRectangularProductWords.read_shift]
  congr 1
  unfold matrixEntryIndex
  ring

end NLAFFTClientBatchIdentityMinusGeometry
