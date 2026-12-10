module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedFactoredNumeratorWork
public import SpectralRegularisation.Implementation.RootBatchOriginalAfterTransformWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups NLANodewiseQuotient

def groupPole {n r l : ℕ} (left : Bool) (D : SourceData n r l) (levels : Fin n→ℕ) (start j : ℕ) : ℂ :=
  if h:start+j<n then sourcePole left D (sortedPermutation levels ⟨start+j,h⟩) else 0

theorem FactoredNumerator.source_group_rows {n r l start count matrix poles b q : ℕ}
    {D : SourceData n r l} {left : Bool} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {source f : MachineState}
    (h : FactoredNumerator left D levels start count matrix poles b q U source f) (inside : start+count≤n)
    (z : ℂ) (node : complexWord f.memory (f.indices 132750)=z) (cap : f.indices 132750+2≤f.indices 31) :
    SourceGroupRows f count q (fun p i k=>complexPlane p (U i k)) z (groupPole left D levels start) := by
  refine ⟨node,cap,?_,?_,?_,?_⟩
  · intro j hj
    have range : start+j<n:=by omega
    rw [h.pole_ptr,groupPole,dif_pos range]
    exact h.raw.nodes j hj ⟨start+j,range⟩ rfl
  · intro j hj;rw [h.pole_ptr];have guard:=h.pole_span;omega
  · intro i hi j hj
    rw [h.source_ptr,h.width];rw [h.width] at hj
    have e : (i+1)*numeratorWidth left r l≤count*numeratorWidth left r l:=Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul,one_mul] at e
    have cap:=h.exceptional_span
    rw [Nat.mul_assoc];omega
  · intro i hi j hj
    rw [h.width] at hj
    rw [h.source_ptr,h.width]
    have row : NLAPolynomialDegree.readComplex f.memory (matrix+2*i*numeratorWidth left r l) j=
        NLAPolynomialDegree.readComplex f.memory matrix (i*numeratorWidth left r l+j):=by
      unfold NLAPolynomialDegree.readComplex;congr 2 <;> ring
    rw [row,h.factors i hi j hj]
    apply Finset.sum_congr rfl;intro k _
    simp only [thinFactorWord,h.width]
    rfl
end NLARootBatch.ReferenceTransport
end
