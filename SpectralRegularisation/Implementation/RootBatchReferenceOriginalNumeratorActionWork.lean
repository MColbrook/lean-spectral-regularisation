module

public import SpectralRegularisation.Implementation.RootBatchReferenceSelectedSourceRecordWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.PrecisionGroups
/-- The exact unquantized exceptional row in the selected target scene. -/
theorem stored_original_numerator {n r l start rows b d matrix poles q : ℕ} {left : Bool}
    {D : SourceData n r l} {levels : Fin n→ℕ} {U : ℕ→ℕ→ℂ} {src image f : MachineState} {rc rb : Bool→ℕ}
    (cf : FactoredNumerator left D levels start rows matrix poles b q U src image)
    (fields : LoadedReferenceFields rows b d q image f rc rb)
    (mem : f.memory=image.memory) (width : f.indices 143000=numeratorWidth left r l)
    (j : ℕ) (hj : j<rows) (idx : Fin n) (pos : idx.val=start+j) :
    originalTerm f left j=
      ∑ t∈Finset.range (numeratorWidth left r l),scaledNumeratorEntry left D (sortedPermutation levels idx) t*compactValue f left t :=by
  have ptr:f.indices 132754=matrix:=(show f.indices 132754=image.indices 132754 from fields.natData (8,132754) (by decide)).trans cf.source_ptr
  unfold originalTerm;rw [width]
  apply Finset.sum_congr rfl;intro t ht
  have stored:=cf.raw.words j hj idx pos t (Finset.mem_range.mp ht)
  rw [ptr,mem];congr 1
  apply Eq.trans _ stored
  unfold NLAPolynomialDegree.readComplex;congr 2 <;> ring
end NLARootBatch.ReferenceTransport
end
