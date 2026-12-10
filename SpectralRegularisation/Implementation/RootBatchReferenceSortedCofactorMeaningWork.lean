module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedNumeratorLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferencePrecision

def numeratorWidth (left : Bool) (r l : ℕ) : ℕ := if left then l else r
def rawNumeratorEntry {n r l : ℕ} (left : Bool) (D : SourceData n r l) (i : Fin n) (j : ℕ) : ℂ :=
  if left then if ok : j<l then D.S i ⟨j,ok⟩ else 0
  else if ok : j<r then D.Q i ⟨j,ok⟩ else 0

def scaledNumeratorEntry {n r l : ℕ} (left : Bool) (D : SourceData n r l) (i : Fin n) (j : ℕ) : ℂ :=
  ((if left then (2:ℝ)^NLARootRealDyadicCount.ceiling (rowLength D.W₀ i) else 1):ℝ) *
    rawNumeratorEntry left D i j

theorem complex_row_address (mem : ℕ→ℝ) (base i width j : ℕ) :
    NLAPolynomialDegree.readComplex mem (base+2*(i*width)) j=
    NLAPolynomialDegree.readComplex mem base (i*width+j) := by
  unfold NLAPolynomialDegree.readComplex
  rw [show base+2*(i*width)+2*j=base+2*(i*width+j) by omega]

theorem numerator_width {n r l F : ℕ} {D : SourceData n r l} {a : MachineState}
    (h : NumeratorInputs D F a) (left : Bool) :
    a.indices (rowWidthPort left)=numeratorWidth left r l := by
  cases left
  · exact h.right_rank
  · exact h.left_rank

theorem numerator_source_span {n r l F : ℕ} {D : SourceData n r l} {a : MachineState}
    (h : NumeratorInputs D F a) (left : Bool) :
    a.indices (rowSourcePort left)+2*n*a.indices (rowWidthPort left)≤F := by
  rw [numerator_width h left]
  cases left
  · exact h.right_span
  · exact h.left_span

theorem numerator_original_entry {n r l F : ℕ} {D : SourceData n r l} {a : MachineState}
    (h : NumeratorInputs D F a) (left : Bool) (i : Fin n) (j : ℕ) (inside : j<numeratorWidth left r l) :
    NLAPolynomialDegree.readComplex a.memory
      (a.indices (rowSourcePort left)+2*(i.val*a.indices (rowWidthPort left))) j=rawNumeratorEntry left D i j := by
  rw [complex_row_address,numerator_width h left]
  cases left
  · change j<r at inside
    simpa only [NLAFFTClientCauchyDenseCanonicalData.rawMatrix,rowSourcePort,numeratorWidth,rawNumeratorEntry,Bool.false_eq_true,
      if_false,dif_pos inside] using congrFun (congrFun h.q i) (⟨j,inside⟩:Fin r)
  · change j<l at inside
    simpa only [NLAFFTClientCauchyDenseCanonicalData.rawMatrix,rowSourcePort,numeratorWidth,rawNumeratorEntry,if_true,dif_pos inside]
      using congrFun (congrFun h.left i) (⟨j,inside⟩:Fin l)
end NLARootBatch.ReferenceTransport
end
