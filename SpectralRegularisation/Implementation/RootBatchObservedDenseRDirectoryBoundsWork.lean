module

public import SpectralRegularisation.Implementation.RootBatchObservedDenseRAllocatorBoundsWork
public import SpectralRegularisation.Implementation.RootBatchSourceBoundsThroughQTailWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 36000
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport NLARootBatch.PrecisionGroups
  NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
  NLARootBatch.FinalQ NLARootBatch.MomentConstruction
open scoped Matrix.Norms.L2Operator InnerProduct

theorem directory_dense_allocator_bounds {p:Parameters} {A base:CMatrix p.n} {j dest:ℕ}
    {original ready flagState:MachineState}
    (obs:RoundObservation p A base j original ready flagState) (flag:flagState.indices 114016=2)
    (s:MachineState) (pc:s.pc=0) (initialMem:ℕ→ℝ)
    (view:SourceView p.n (fun i:Fin p.n=>recordLevel p.L (weight ready i)) (physicalX p.n original)
      (physicalW p.n original) (physicalValues p.n original) dest s)
    (dir:DirectoryComplete (orderedLevel (fun i:Fin p.n=>recordLevel p.L (weight ready i)))
      dest (dest+5*p.n) initialMem s) (pointer:s.indices 180013=dest)
    {ticks:ℕ} {h:MachineState} (actual:execute factorDirectory ticks s=some h)
    (stop:Halted factorDirectory h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 31 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 31 := by
  let a:=routedDimension s
  let z:MachineState:={a with pc:=0}
  obtain ⟨route,hr⟩:=route_directory_dimension s pc
  have dimension:z.indices 0=p.n:=by simpa [z,a,routedDimension] using dir.cursor
  have source:=(routing_keeps_source view).1
  have sourceZ:=source.transport (g:=z) source.live (fun _ _=>rfl) (fun _ _=>rfl)
  obtain ⟨t,g,Q,R,U,V,go,hg,_⟩:=both_actual_sorted_banks obs flag z rfl dimension sourceZ
  have bounds:=both_sorted_dense_allocator_bounds obs flag z rfl dimension sourceZ go hg
  have combined:=execute_sequence useDirectoryDimension bothSortedFactors s a g 2 t route hr go
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual combined stop (halted_sequence _ _ _ hg)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 31 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 31
  simpa [z,a,routedDimension] using bounds

theorem observed_factors_dense_allocator_bounds {p:Parameters} {A base:CMatrix p.n} {j v ticks:ℕ}
    {s ready selected h:MachineState} (obs:RoundObservation p A base j s ready selected)
    (controls:RoundControls p s) (scan:execute secondSelector v {s with pc:=0}=some selected)
    (done:Halted secondSelector selected) (flag:selected.indices 114016=2)
    (actual:execute actualBatchFactors ticks {selected with pc:=0}=some h) (stop:Halted actualBatchFactors h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 31 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 31 := by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  obtain ⟨t,u,ordered,d,_,_,directory,dh,dir,ptr,source,_,_,_,loNorm,loSort,loGroups⟩:=
    fresh_directory_from_batch_exit obs controls scan done flag
  let z:MachineState:={d with pc:=0}
  have view:=source.transport (g:=z) source.live (fun _ _=>rfl) (fun _ _=>rfl)
  have cert:DirectoryComplete (orderedLevel levels) (ordered.indices 31) (ordered.indices 31+5*p.n) ordered.memory z:=
    ⟨dir.count,dir.cursor,dir.rows,dir.memory,dir.frontier⟩
  obtain ⟨w,g,Q,R,U,V,go,hg,_⟩:=stored_banks_after_directory obs flag z rfl ordered.memory view cert ptr
  have bounds:=directory_dense_allocator_bounds obs flag z rfl ordered.memory view cert ptr go hg
  have above:s.indices 31≤d.indices 31:=by rw [ptr] at loGroups;exact loGroups.trans source.live
  have combined:=execute_sequence sortedDirectoryProgram factorDirectory {selected with pc:=0} d g (t+1+u) w directory dh go
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual combined stop (halted_sequence _ _ _ hg)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 31 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 31
  exact ⟨above.trans bounds.1,above.trans bounds.2.1,bounds.2.2.1,bounds.2.2.2⟩

theorem observed_final_q_dense_r_intervals {p:Parameters} {A base:CMatrix p.n} {j v ticks:ℕ}
    {s ready selected h:MachineState} (obs:RoundObservation p A base j s ready selected)
    (controls:RoundControls p s) (scan:execute secondSelector v {s with pc:=0}=some selected)
    (done:Halted secondSelector selected) (flag:selected.indices 114016=2)
    (actual:execute actualBatchWithFinalQ ticks {selected with pc:=0}=some h) (stop:Halted actualBatchWithFinalQ h) :
    s.indices 31≤h.indices 178241 ∧ s.indices 31≤h.indices 178111 ∧
      h.indices 178241+2*(p.n*p.n)≤h.indices 183040 ∧ h.indices 178111+2*(p.n*p.n)≤h.indices 183040 := by
  obtain ⟨u,z,Q,R,U,V,first,hz,ct,cq,cu,uq,uu,qword,rword,dense,count,source,rows,dim,dirSpan,qrSpace,rSpace,rBound,vBound,_⟩:=
    usable_factors_from_batch_exit obs controls scan done flag
  let a:MachineState:={z with pc:=0}
  have leftSpan:=dense.separate
  have leftEnd:=dense.live
  have live(side:Bool):a.indices (qPort side)+2*(p.n*p.n)≤a.indices 31:=by
    cases side
    · change z.indices 178240+denseSize p.n≤z.indices 31;omega
    · change z.indices 178110+denseSize p.n≤z.indices 31;omega
  have n1:1≤p.n:=by have:=p.order;omega
  have er:=plain_q_entries a false Q qword uq
  have el:=plain_q_entries a true U dense.columns uu
  have units(side:Bool):∀i<p.n,∀j<p.n,‖plainQ a side p.n i j‖≤1:=by cases side;exact er.1;exact el.1
  obtain ⟨w,g,q,raw,second,hg,time,records,entriesAt,unused,rs,ls,heap,old,keep⟩:=
    allocated_final_q_records a rfl p.n p.L n1 p.level_positive (level_floors p).2.1 dim live units
  have bounds:=observed_factors_dense_allocator_bounds obs controls scan done flag first hz
  have right:g.indices 178241=z.indices 178241:=keep _ (by decide) (by decide) (by decide)
  have left:g.indices 178111=z.indices 178111:=keep _ (by decide) (by decide) (by decide)
  have combined:=execute_sequence actualBatchFactors allocateAndPackQ {selected with pc:=0} z g u w first hz second
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ actual combined stop (halted_sequence _ _ _ hg)).2
  rw [eq]
  change s.indices 31≤g.indices 178241 ∧ s.indices 31≤g.indices 178111 ∧
    g.indices 178241+2*(p.n*p.n)≤g.indices 183040 ∧ g.indices 178111+2*(p.n*p.n)≤g.indices 183040
  rw [right,left,rs]
  exact bounds
#print axioms directory_dense_allocator_bounds
#print axioms observed_factors_dense_allocator_bounds
#print axioms observed_final_q_dense_r_intervals
end NLARootMixedQR
end
