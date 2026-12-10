module

public import SpectralRegularisation.Implementation.RootBatchReferenceCurrentScheduleInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode NLAFastL1RecordMemory
/-- Occupancy test from the stored sorted keys. The proof of the measured rank test
uses the program decomposition of RootAssemblyMomentPrepareSpatialRankWork. -/
theorem coarse_rank_test {k T base top h:ℕ}(x:Fin k→ℂ)(j:Fin k)(a:MachineState)(pc:a.pc=0)
    (source:TicketSpatialSource x T base top a)(ht:h≤T)(ord:a.indices 190345=h)(rank:a.indices 190521=j.val):
    ∃t f,execute prepareSpatialRank t a=some f ∧ Halted prepareSpatialRank f ∧ t≤36 ∧ f.memory=a.memory ∧
      (f.indices 190510=1 ↔ FirstCellRank x h j) ∧ (f.indices 190510=0 ∨ f.indices 190510=1) ∧ f.indices 190528=0 ∧
      (∀i,i∉rankIndexChanges→f.indices i=a.indices i) ∧ ∀i,i∉rankRealChanges→f.registers i=a.registers i:=by
  obtain ⟨u,g,ex,hg,cu,mg,_,sorted,_,ix,rr⟩:=reopen_spatial_level x h base a pc source.size ord source.stride source.ptr source.depth (source.levels h ht)
  let g0:MachineState:={g with pc:=0}
  have rows:ReadsRows g0.memory (g0.indices 114352) (sortedCells x h):=by
    change ReadsRows g.memory (g.indices 114352) _;rw [mg,sorted];exact (source.levels h ht).rows
  obtain ⟨v,f,scan,hf,cv,cx,cy,first,binary,mf,iy,ry⟩:=inspect_rank_cell x h j g0 rfl ((ix _ (by decide)).trans rank) rows
  let z:=relocateState reopenSpatialLevel.length f
  let z0:MachineState:={z with pc:=0}
  let zeros:List Assignment:=[.literal 190528 0]
  let y:=run zeros z0
  let out:=relocateState (sequenceProgram reopenSpatialLevel inspectRankCell).length y
  obtain ⟨zz,hz,_⟩:=program_correct zeros z0 rfl
  have joined:=execute_sequence _ _ _ _ _ _ _ ex hg scan
  have halted:Halted (sequenceProgram reopenSpatialLevel inspectRankCell) z:=halted_sequence _ _ _ hf
  have mem:out.memory=a.memory:=(run_memory zeros z0).trans (mf.trans mg)
  have yi(i:ℕ)(hi:i≠190528):out.indices i=f.indices i:=by
    change (run zeros z0).indices i=z0.indices i
    simp [zeros,run,applyAssignment,destination,value,Function.update_of_ne hi]
  have yr(i:ℕ):out.registers i=f.registers i:=congrFun (run_reals zeros z0) i
  have ixall(i:ℕ)(hi:i∉rankIndexChanges):out.indices i=a.indices i:=by
    have split:i∉[190488,190489,190459,190362,180012,114352] ∧ i∉[190501,190502,190503,190504,190505,190506,190507,190510] ∧ i≠190528:=by
      simpa only [rankIndexChanges,List.mem_cons,List.not_mem_nil,or_false,not_or,and_assoc] using hi
    exact (yi i split.2.2).trans ((iy _ split.2.1).trans (ix _ split.1))
  have rrall(i:ℕ)(hi:i∉rankRealChanges):out.registers i=a.registers i:=by
    have split:i≠190459 ∧ i≠190460 ∧ i∉[190495,190496,190508,190509]:=by simpa only [rankRealChanges,List.mem_cons,List.not_mem_nil,or_false,not_or,and_assoc] using hi
    exact (yr i).trans ((ry i split.2.2).trans (rr i split.1 split.2.1))
  refine ⟨_,out,execute_sequence _ _ _ _ _ _ _ joined halted zz,halted_sequence _ _ _ hz,?_,mem,?_,?_,?_,ixall,rrall⟩
  · change u+1+v+1+1≤36;omega
  · rw [yi 190510 (by decide)];exact first
  · rw [yi 190510 (by decide)];exact binary
  · change (run zeros z0).indices 190528=0;simp [zeros,run,applyAssignment,destination,value]
end NLARootBatch.MomentGeometry
end
