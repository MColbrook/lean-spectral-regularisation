module

public import SpectralRegularisation.Implementation.RootBatchReferenceComputeAndPublishCurrentWork
public import SpectralRegularisation.Implementation.RootBatchReferenceQueryRegionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.LocalTarget NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLAResolventTrueVectors NLARootBatch.Gather
theorem unchanged_sorted_poles {n r l r' l':ℕ}(D:SourceData n r l)(E:SourceData n r' l')
    (lv:Fin n→ℕ)(d:ℕ)(side:Bool)(vals:E.eigenvals=D.eigenvals):
    sortedLowPole E lv side d=sortedLowPole D lv side d:=by
  funext i;cases side <;>simp [sortedLowPole,sourcePole,vals]
theorem reopen_static_windows {n d p T floor dir live:ℕ}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a f:MachineState}
    (stored:StoredAtlasWindows p T floor dir live x R a.memory)(up:live≤f.indices 31)
    (descriptor:∀i,Nat.le dir i → Nat.lt i (slotEnd dir (T+1) (n-d)) → f.memory i=a.memory i)
    (pool:∀i,Nat.le floor i → Nat.lt i live → f.memory i=a.memory i):
    StoredAtlasWindows p T floor dir (f.indices 31) x R f.memory:=stored.copy up descriptor pool
end NLARootBatch.MomentGeometry
end
