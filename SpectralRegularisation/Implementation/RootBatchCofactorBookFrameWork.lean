module

public import SpectralRegularisation.Implementation.RootBatchStoredOrdinalCofactorBookWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootGeneralCandidate
theorem StoredCofactorBook.transport {n r s m:ℕ} {D:SourceData n r s} {z:Fin n→ℂ} {p:Selected D z}
    {ids:Fin m→Fin n} {a b:MachineState} (book:StoredCofactorBook D z p ids a) (mem:b.memory=a.memory)
    (cnt:b.indices 177004=a.indices 177004)
    (ports:∀ k,k∈[177016,177017,177018,177019,184209,184210] → b.indices k=a.indices k):StoredCofactorBook D z p ids b:=by
  refine ⟨(ports _ (by decide)).trans book.rightWidth,(ports _ (by decide)).trans book.leftWidth,cnt.trans book.amount,?_,?_⟩
  · intro side j;rw [mem,ports (savedScalePort side) (by cases side <;> decide)];exact book.scale side j
  · intro side j k inside
    rw [mem,ports (savedScalePort side) (by cases side <;> decide),ports (sourcePort side 177018) (by cases side <;> decide)]
    exact book.row side j k inside
end NLARootBatch.Packed
end
