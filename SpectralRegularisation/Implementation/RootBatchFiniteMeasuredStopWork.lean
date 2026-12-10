module

public import SpectralRegularisation.Implementation.RootBatchControlledIterationsWork

@[expose] public section
noncomputable section
namespace NLARootBatch.Iterate
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
theorem reach_measured_stop (body:Program)(K:ℕ)(inv:ℕ→MachineState→Prop)
    (advance:∀i s,i<K → s.indices 107700<s.indices 114013 → inv i s →
      ∃u v,execute body u {s with pc:=0}=some v ∧ Halted body v ∧ v.indices 130802=i+1 ∧ v.indices 107710=K ∧ inv (i+1) v)
    (rem i:ℕ)(s:MachineState)(limit:i+rem=K)(used:s.indices 130802=i)(cap:s.indices 107710=K)(initial:inv i s):
    ∃k t last,i≤k ∧ k≤K ∧ execute (code body) t {s with pc:=0}=some {last with pc:=finish body} ∧
      Halted (code body) {last with pc:=finish body} ∧ inv k last ∧ (k=K ∨ last.indices 114013≤last.indices 107700):=by
  induction rem generalizing i s with
  | zero =>
    have done:¬s.indices 130802<s.indices 107710:=by omega
    exact ⟨i,1,s,le_rfl,by omega,by simp [execute,step,code,header,embedProgram,done],halted _ _,initial,Or.inl (by omega)⟩
  | succ rem stepCase =>
    have room:s.indices 130802<s.indices 107710:=by omega
    by_cases enough:s.indices 107700<s.indices 114013
    · obtain ⟨u,g,run,hg,rank,read,next⟩:=advance i s (by omega) enough initial
      obtain ⟨a,v,f,low,hi,go,stop,out,branch⟩:=stepCase (i+1) g (by omega) rank read next
      have one:=one_body room enough run hg
      exact ⟨a,2+u+1+v,f,by omega,hi,by rw [execute_add,one,Option.bind_some];exact go,stop,out,branch⟩
    · exact ⟨i,2,s,le_rfl,by omega,by simp [execute,step,code,header,embedProgram,room,enough],halted _ _,initial,Or.inr (by omega)⟩
end NLARootBatch.Iterate
end
