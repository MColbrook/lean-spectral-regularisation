module

public import SpectralRegularisation.Implementation.SelectedCofactorBatchMeaningWork
public import SpectralRegularisation.Implementation.StridedRowCopyExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchWords
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLASelectedCofactorBatchLayout

theorem matrixWords_prefix (k source bound : ℕ) (original memory : ℕ→ℝ)
    (hSep : source+2*k*k≤ bound) (hm : ∀x,x<bound → memory x=original x) :
    NLAAdjugateMinorAlgebra.matrixWords memory source k=
      NLAAdjugateMinorAlgebra.matrixWords original source k :=
  NLAAdjugateStateInvariant.matrixWords_of_prefix k source bound original memory hSep hm

theorem read_row (memory : ℕ→ℝ) (k output node i : ℕ) :
    readComplex memory (rowBase k output node) i=
      readComplex memory output (node*k+i) := by
  unfold rowBase
  rw [show output+2*node*k=output+2*(node*k) by ring]
  exact NLAGeneralRectangularProductWords.read_shift memory output (node*k) i

theorem row_word_end (k output node i : ℕ) (hi : i<k) :
    output+2*(node*k+i)+2≤ rowBase k output node+2*k := by
  unfold rowBase
  nlinarith only [hi]

theorem row_word_before_work (count k output node i : ℕ)
    (hn : node<count) (hi : i<k) :
    output+2*(node*k+i)+2≤ workBase count k output :=
  (row_word_end k output node i hi).trans (row_end_before_work count k output node hn)

theorem row_word_before_next (k output oldNode node i : ℕ)
    (hNode : oldNode<node) (hi : i<k) :
    output+2*(oldNode*k+i)+2≤ rowBase k output node := by
  have h:=Nat.mul_le_mul_right k (Nat.succ_le_of_lt hNode)
  unfold rowBase
  nlinarith only [h,hi]

theorem copied_complex_row (k source output : ℕ) (original memory : ℕ→ℝ)
    (h : NLAStridedRowCopyData.Copied original memory k k source output 1 k)
    (i : ℕ) (hi : i<k) :
    readComplex memory output i=readComplex original source i := by
  apply Complex.ext
  · simpa only [readComplex,Nat.zero_mul,Nat.add_zero] using h 0 (by decide) (2*i) (by omega)
  · simpa only [readComplex,Nat.zero_mul,Nat.add_zero,Nat.add_assoc] using
      h 0 (by decide) (2*i+1) (by omega)

theorem past_row_preserved (k output oldNode node i : ℕ)
    (original memory : ℕ→ℝ) (hNode : oldNode<node) (hi : i<k)
    (hm : ∀x,x<rowBase k output node ∨ rowBase k output node+2*k≤ x →
      memory x=original x) :
    readComplex memory output (oldNode*k+i)=
      readComplex original output (oldNode*k+i) :=
  NLAGeneralRectangularProductWords.read_prefix memory original (rowBase k output node)
    output (oldNode*k+i) (fun x hx=>hm x (Or.inl hx))
      (row_word_before_next k output oldNode node i hNode hi)

theorem row_preserved_below_work (count k output node i : ℕ)
    (original memory : ℕ→ℝ) (hNode : node<count) (hi : i<k)
    (hm : ∀x,x<workBase count k output → memory x=original x) :
    readComplex memory output (node*k+i)=readComplex original output (node*k+i) :=
  NLAGeneralRectangularProductWords.read_prefix memory original (workBase count k output)
    output (node*k+i) hm (row_word_before_work count k output node i hNode hi)

end NLASelectedCofactorBatchWords
