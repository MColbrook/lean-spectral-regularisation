module

public import SpectralRegularisation.Implementation.RootAssemblyQRPhaseConsumerBanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1300000
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLARootBatch.ReferencePrecisionMachine NLARootBatch.ReferenceTransport
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootRecurrentSelector NLAIndividualReferenceSelector
  NLABalancedRecoveryStageSequence
theorem batch_factors_preserve_input {p:Parameters} {A base:CMatrix p.n} {j v t:ℕ} {s ready selected f:MachineState}
    (obs:RoundObservation p A base j s ready selected) (controls:RoundControls p s)
    (scan:execute secondSelector v {s with pc:=0}=some selected) (done:Halted secondSelector selected)
    (flag:selected.indices 114016=2) (actual:execute actualBatchFactors t {selected with pc:=0}=some f)
    (halt:Halted actualBatchFactors f):
    s.indices 31≤f.indices 31 ∧ ∀ addr,addr<s.indices 31 → f.memory addr=s.memory addr := by
  let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  obtain ⟨k,u,ordered,d,sort,sortH,directory,dh,dir,ptr,source,_⟩:=directory_from_batch_exit obs controls scan done flag
  obtain ⟨k',ord,sort',sortH',_,_,_,sortedTop,sortedMem,_⟩:=
    sort_from_batch_exit_with_count obs flag (rescan_parameter_words controls scan).2
  have same:ordered=ord:=(execute_halted_trace_unique _ _ _ _ _ _ sort sort' sortH sortH').2
  subst ord
  let z:MachineState:={d with pc:=0}
  have view:=source.transport (g:=z) source.live (fun _ _=>rfl) (fun _ _=>rfl)
  have cert:DirectoryComplete (orderedLevel levels) (ordered.indices 31) (ordered.indices 31+5*p.n) ordered.memory z:=
    ⟨dir.count,dir.cursor,dir.rows,dir.memory,dir.frontier⟩
  obtain ⟨w,g,_,_,_,_,go,hg,_,_,_,_,_,_,_,_,_,_,_,_,_,before,_,_,grows,_⟩:=
    stored_banks_after_directory obs flag z rfl ordered.memory view cert ptr
  have total:=execute_sequence _ _ _ _ _ _ _ directory dh go
  have sameOut: f=relocateState sortedDirectoryProgram.length g :=
    (execute_halted_trace_unique _ _ _ _ _ _ actual total halt (halted_sequence _ _ _ hg)).2
  have oldSort :=obs.frame.grows
  have front: z.indices 31=ordered.indices 31+5*p.n:=dir.frontier
  have previous:s.indices 31≤ordered.indices 31:=by omega
  rw [sameOut]
  refine ⟨?_,?_⟩
  · change s.indices 31≤g.indices 31;omega
  · intro addr small
    exact (before addr (by omega)).trans ((dir.memory addr (Or.inl (by omega))).trans
      ((sortedMem addr (by omega)).trans (obs.frame.old_memory addr small)))
end NLARootMixedQR
end
