module

public import SpectralRegularisation.Implementation.RootBatchReferenceOppositeSpatialTransportWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LocalTarget NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
theorem SavedHierarchy.relocate {k T start live floor:ℕ}{x:Fin k→ℂ}{side:Bool}{a:MachineState}
    (saved:SavedHierarchy side x T start live floor a)(offset:ℕ):
    SavedHierarchy side x T start live floor (relocateState offset a):=by
  obtain ⟨prior,q,lo,present,ram,idx⟩:=saved.data;exact ⟨prior,q,lo,present,ram,idx⟩
theorem ResidentSpatialSide.relocate {n d prec T floor dir:ℕ}{x:Fin (n-d)→ℂ}{side:Bool}{R:ℕ→ℕ→ℂ}{a:MachineState}
    (resident:ResidentSpatialSide side x prec T floor dir R a)(offset:ℕ):
    ResidentSpatialSide side x prec T floor dir R (relocateState offset a):=by
  obtain ⟨st,en,h⟩:=resident.query
  exact ⟨resident.windows,st,en,h.relocate offset⟩
end NLARootBatch.MomentGeometry
end
