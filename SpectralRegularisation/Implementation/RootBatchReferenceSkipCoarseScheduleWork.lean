module

public import SpectralRegularisation.Implementation.RootBatchReferenceWriteCoarseScheduleWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureRankPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence
def ticketSourcePorts:List ℕ:=[190490,190302,190492,190491,190425,190365,190544,190340]
theorem TicketSpatialSource.transport {k T base top:ℕ}{x:Fin k→ℂ}{a f:MachineState}
    (v:TicketSpatialSource x T base top a)(idx:∀ j,j∈ticketSourcePorts → f.indices j=a.indices j)
    (mem:∀ z,z<top → f.memory z=a.memory z):TicketSpatialSource x T base top f:=by
  have dt:=idx 190544 (by decide);have dp:=idx 190340 (by decide)
  refine ⟨(idx _ (by decide)).trans v.size,(idx _ (by decide)).trans v.height,(idx _ (by decide)).trans v.stride,
    (idx _ (by decide)).trans v.ptr,(idx _ (by decide)).trans v.depth,(idx _ (by decide)).trans v.leaves,
    dt.symm ▸ v.tableRoom,?_,dp.symm ▸ v.pathRoom,?_,v.room,?_⟩
  · intro i cap;rw [dt,mem _ (by have:=v.tableRoom;omega)];exact v.table i cap
  · rw [dp];exact path_from_prefix x T _ top _ _ v.pathRoom mem v.path
  · intro h cap;exact (v.levels h cap).transport (fun z _ lo=>mem z (lo.trans_le (v.room h cap)))
def guardedCoarseSchedule(side:Bool):=sequenceProgram prepareSpatialRank (spatialBranch (writeCoarseSchedule side))
theorem skip_coarse_schedule {k h base:ℕ} (side:Bool) (x:Fin k→ℂ)(j:Fin k)(a:MachineState)(pc:a.pc=0)
    (ready:SpatialLevelReady x h base a)(rank:a.indices 190521=j.val)(off:¬FirstCellRank x h j):
    ∃ t f,execute (guardedCoarseSchedule side) t a=some f ∧ Halted (guardedCoarseSchedule side) f ∧ t≤38 ∧
      f.memory=a.memory ∧ (∀ q,q∉rankIndexChanges → f.indices q=a.indices q) ∧ ∀ q,q∉rankRealChanges → f.registers q=a.registers q:=by
  obtain ⟨t,b,pre,hb,tc,bm,_,flag,bin,_,bi,br⟩:=prepare_spatial_rank x h base j a pc ready rank
  have skip:b.indices 190510=0:=bin.resolve_right (mt flag.mp off)
  let e:MachineState:={b with pc:=0}
  obtain ⟨go,hf⟩:=spatial_branch_false (writeCoarseSchedule side) e rfl skip
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hb go,halted_sequence _ _ _ hf,by omega,bm,bi,br⟩
end NLARootBatch.MomentGeometry
end
