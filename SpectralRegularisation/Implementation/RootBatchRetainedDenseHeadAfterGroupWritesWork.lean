module

public import SpectralRegularisation.Implementation.RootBatchRetainedGrowingSourceAfterInPlaceRefreshWork
public import SpectralRegularisation.Implementation.RootBatchOriginalGrowingHeadTablesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ExactHead
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.ReferenceTransport NLARootBatch.Log.Pack
theorem ReferenceHeadView.after_group_refresh {n d F:ℕ}{lv:Fin n→ℕ}{X W:CMatrix n}{v:Fin n→ℂ}{R:Bool→CMatrix n}{a b:MachineState}
    (h:ReferenceHeadView lv X W v R d F a)(up:a.indices 31≤b.indices 31)
    (source:SourceView n lv X W v F b)(dim:b.indices 180000=a.indices 180000)(cut:b.indices 185150=a.indices 185150)
    (ports:∀ side,b.indices (trianglePort side)=a.indices (trianglePort side))
    (words:∀ (side : Bool) (i : ℕ), a.indices (trianglePort side) ≤ i → i < a.indices (trianglePort side) + 2*(n*n) → b.memory i = a.memory i):
    ReferenceHeadView lv X W v R d F b:=by
  refine ⟨dim.trans h.dim,cut.trans h.cut,?_,source⟩
  intro side
  obtain ⟨value,live⟩:=h.banks side
  constructor
  · rw [ports];exact (rectangular_words_on_segment (words side)).trans value
  · rw [ports];exact live.trans up
end NLARootBatch.ExactHead
end
