module

public import SpectralRegularisation.Implementation.RootAssemblyQRPairRoutingWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedSourceViewWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLARootBatch.ReferenceTransport

theorem routing_keeps_source {n frozen:ℕ} {levels:Fin n→ℕ} {X W:CMatrix n} {poles:Fin n→ℂ}
    {s:MachineState} (view:SourceView n levels X W poles frozen s):
    SourceView n levels X W poles frozen (routedDimension s) ∧ SourceView n levels X W poles frozen (savedRight s):=by
  constructor
  · apply view.transport
    · simpa [routedDimension] using view.live
    · exact fun _ _=>rfl
    · intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [routedDimension]
  · apply view.transport
    · simpa [savedRight] using view.live
    · exact fun _ _=>rfl
    · intro i h
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [savedRight]
end NLARootMixedQR
end
