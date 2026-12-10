module

public import SpectralRegularisation.Implementation.RootBatchReferenceSavedHierarchyWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBoundedPreparedSideWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.LocalTarget NLANaturalIndexCode
structure ResidentSpatialSide {n d:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(prec T floor dir:ℕ)(R:ℕ→ℕ→ℂ)(a:MachineState):Prop where
  windows : @StoredAtlasWindows n d prec T floor dir (a.indices 31) x R a.memory
  query : ∃ start live,SavedHierarchy side x T start live floor a
theorem resident_after_unchanged_regions {n d prec T floor dir:ℕ}{x:Fin (n-d)→ℂ}{side:Bool}{R:ℕ→ℕ→ℂ}{a f:MachineState}
    (w:StoredAtlasWindows prec T floor dir (a.indices 31) x R a.memory)
    {start live:ℕ}(q:SavedHierarchy side x T start live floor a)
    (up:a.indices 31≤f.indices 31)
    (descriptor:∀i,Nat.le dir i → Nat.lt i (slotEnd dir (T+1) (n-d)) → f.memory i=a.memory i)
    (pool:∀i,Nat.le floor i → Nat.lt i (a.indices 31) → f.memory i=a.memory i)
    (keys:∀u v,(u,v)∈sourceControlPairs → f.indices (permanentGeometryPort side v)=a.indices (permanentGeometryPort side v)):
    StoredAtlasWindows prec T floor dir (f.indices 31) x R f.memory ∧ SavedHierarchy side x T start live floor f:=by
  obtain ⟨_,_,_,here,_,_⟩:=q.data
  exact ⟨w.copy up descriptor pool,q.transport up (fun i l h=>pool i l (Nat.lt_of_lt_of_le h here)) keys⟩
end NLARootBatch.MomentGeometry
end
