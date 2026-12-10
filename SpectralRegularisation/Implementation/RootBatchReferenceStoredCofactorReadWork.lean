module

public import SpectralRegularisation.Implementation.RootBatchReferenceReachedSourcePanelsWork
public import SpectralRegularisation.Implementation.RootBatchStoredOrdinalCofactorBookWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.PrecisionGroups NLARootBatch.OccupiedGroups NLARootIndividualReference NLARootLocalStagePotential
  NLAIndividualReferenceSelector NLARootBatch.TriangularPreparation NLARootBatch.FinalQ NLARootMixedQR NLANodewiseQuotient
open scoped Matrix.Norms.L2Operator

open NLARootBatch.ReferenceStarter NLARootGeneralCandidate

def storedTargetScale (a:MachineState) (side:Bool) {m:ℕ} (j:Fin m):ℝ:=
  a.memory (a.indices (savedScalePort side)+j.val)

theorem cofactor_book_read {n r l m:ℕ} {D:SourceData n r l} {z:Fin n→ℂ} {pick:Selected D z} {a:MachineState} {ids:Fin m→Fin n}
    (book:StoredCofactorBook D z pick ids a) (side:Bool) (j:Fin m) :
    let i:=ids j
    let w:=numeratorWidth side r l
    let P:=storedTargetScale a side j
    a.indices (sourcePort side 177016)=w ∧ originalScaleOK D z pick side i P ∧
    (∀ k:ℕ,k < w → NLAPolynomialDegree.readComplex a.memory (originalCompactAt a side j.val w) k=
      orientedAdjugateWord side D (z i) (pick.rc i) (pick.lr i) k/(P:ℂ)):=by
  intro i w P
  refine ⟨?_,book.scale side j,?_⟩
  · cases side
    · exact book.rightWidth
    · exact book.leftWidth
  · intro k hk
    have same:w=(if side then l else r):=by cases side <;> rfl
    have raw:=book.row side j k (same ▸ hk)
    change _=originalOutputWord D z pick side (ids j) (storedTargetScale a side j) k
    apply Eq.trans _ raw
    rw [←same]
    apply Complex.ext <;> simp only [originalCompactAt,NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring
end NLARootBatch.ReferenceTransport
end
