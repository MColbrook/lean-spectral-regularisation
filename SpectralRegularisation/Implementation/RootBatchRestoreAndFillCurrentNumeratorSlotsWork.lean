module

public import SpectralRegularisation.Implementation.RootBatchRecoverStagingFromLogControlWork
public import SpectralRegularisation.Implementation.RootBatchRecurrentNumeratorStagingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Log NLANaturalIndexCode NLABalancedRecoveryStageSequence
def recoverAndRefill:=sequenceProgram (program recoverStaging) refillNumerators
theorem staged_numerators_from_current_log {n r l F G K:ℕ} (D:SourceData n r l)(s:MachineState)(pc:s.pc=0)
    (dim:s.indices 130800=n)(base:s.indices 131202=G)(cap:s.indices 107710=K)(inputs:NumeratorInputs D F s)
    (rbound:r≤n)(lbound:l≤n):
    let start:=recordBase n G (K+1)
    let finish:=start+4*(n*n)
    finish≤s.indices 181212 → finish≤s.indices 181213 →
    ∃t f,execute recoverAndRefill t s=some f ∧ Halted recoverAndRefill f ∧ t≤12*n*(r+l)+63 ∧
      NumeratorInputs D finish f ∧ f.indices 178100=n ∧ f.indices 31=s.indices 31 ∧
      (∀i, i < start ∨ finish ≤ i → f.memory i=s.memory i) ∧
      (∀i,33504 ≤ i → i∉[178100,187300,187301,187302,187303,181212,181213] → f.indices i=s.indices i) ∧
      ∀i,9 ≤ i → f.registers i=s.registers i:=by
  intro start finish nr nl
  obtain ⟨a,ex,ha,buf,order,lo,hi,mem,re,ports⟩:=recover_staging_at_log s pc n G K dim base cap
  let b:MachineState:={a with pc:=0}
  have idx(i:ℕ)(ih:i∈[181210,181211,181212,181213]):b.indices i=s.indices i:=by
    apply ports;all_goals simp only [List.mem_cons,List.not_mem_nil,or_false] at ih ⊢;omega
  have view:NumeratorInputs D F b:=inputs.transport (fun i _=>congrFun mem i) idx
  have bb:OldNumeratorBuffer n b:=⟨buf.order,buf.split,buf.cutoff⟩
  have split:b.indices 187303=finish:=hi
  obtain ⟨v,c,run,stop,price,num,ptr,memory,keep,realWords⟩:=
    stage_recurrent_numerators D b rfl bb view rbound lbound
      (by rw [split,idx _ (by decide)];exact nr) (by rw [split,idx _ (by decide)];exact nl)
  let f:=relocateState (program recoverStaging).length c
  have newWords:NumeratorInputs D finish f:=(split ▸ num).transport (fun _ _=>rfl) (fun _ _=>rfl)
  have fixed(i:ℕ)(high:33504 ≤ i)(h:i∉[178100,187300,187301,187302,187303,181212,181213]):f.indices i=s.indices i:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at h
    exact (keep i high h.2.2.2.2.2.1 h.2.2.2.2.2.2).trans (ports i (by omega) (by simp only [List.mem_cons,List.not_mem_nil,or_false,not_or];tauto))
  refine ⟨15+1+v,f,execute_sequence _ _ _ _ _ _ _ ex ha run,halted_sequence _ _ _ stop,by omega,newWords,
    (keep _ (by decide) (by decide) (by decide)).trans order,ptr.trans (ports _ (by decide) (by decide)),?_,fixed,?_⟩
  · intro i safe
    have hs:b.indices 187300=start:=lo
    exact (memory i (by rwa [hs,split])).trans (congrFun mem i)
  · intro i h;exact (realWords i h).trans (congrFun re i)
end NLARootBatch.ReferenceTransport
end
