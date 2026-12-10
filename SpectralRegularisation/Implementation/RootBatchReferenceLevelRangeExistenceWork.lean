module

public import SpectralRegularisation.Implementation.RootBatchReferenceLocateTargetCellWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPrepareSpatialRankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction
theorem level_range_exists {k h start:ℕ} {x:Fin k→ℂ} {a:MachineState}
    (level:SpatialLevelReady x h start a) (rad:∀ i,‖x i‖≤2) (I:GridKey):
    ∃ l u,LocatedRange x h I l u:=by
  let e:MachineState:={a with pc:=0, registers:=Function.update (Function.update a.registers 190495 (I.1:ℝ)) 190496 (I.2:ℝ)}
  have ready:WindowReady x h start I e:=⟨level.dimension,level.level,level.stride,level.startAddr,level.depth,level.leaves,
    by simpa [e] using level.radix,by simp [e],by simp [e],level.room,level.stored⟩
  obtain ⟨_,f,_,_,_,_,region,_,_,_⟩:=locate_offset x h start 0 I (0,0) e rfl rad ready
  exact ⟨_,_,by simpa [offsetCell] using region⟩
end NLARootBatch.MomentGeometry
end
