module

public import SpectralRegularisation.Implementation.RootBatchReferencePrepareOriginalSpatialSideWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRecurrentSpatialBookWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 240000
set_option maxHeartbeats 6000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.ReferenceTransport NLARootBatch.LocalTarget NLANaturalIndexCode
theorem save_below_geometry {i:ℕ}(side:Bool)(h:i<194000):i∉(persistentGeometryCopies side false).map destination:=by
  have all:∀j∈(persistentGeometryCopies side false).map destination,194000≤j:=by cases side <;>decide +kernel
  exact fun hi=>(Nat.not_le_of_lt h) (all i hi)
theorem opposite_saved_key {u v:ℕ}(hit:(u,v)∈sourceControlPairs):
    permanentGeometryPort false v∈staticCarry ∧ permanentGeometryPort false v∉(persistentGeometryCopies true false).map destination:=by
  simp only [sourceControlPairs,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hit
  rcases hit with h|h|h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩:=h <;>decide +kernel
theorem ResidentSpatialSide.transport {n d prec T floor dir:ℕ}{x:Fin (n-d)→ℂ}{side:Bool}{R:ℕ→ℕ→ℂ}{a f:MachineState}
    (s:ResidentSpatialSide side x prec T floor dir R a)(growth:a.indices 31≤f.indices 31)
    (descriptor:∀i,Nat.le dir i → Nat.lt i (slotEnd dir (T+1) (n-d)) → f.memory i=a.memory i)
    (pool:∀i,Nat.le floor i → Nat.lt i (a.indices 31) → f.memory i=a.memory i)
    (keys:∀u v,(u,v)∈sourceControlPairs → f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v)):
    ResidentSpatialSide side x prec T floor dir R f:=by
  obtain ⟨start,live,query⟩:=s.query
  obtain ⟨w,q⟩:=resident_after_unchanged_regions s.windows query growth descriptor pool keys
  exact ⟨w,start,live,q⟩
end NLARootBatch.MomentGeometry
end
