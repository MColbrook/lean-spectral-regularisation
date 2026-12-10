module

public import SpectralRegularisation.Implementation.RootBatchQRSignOriginalLabelWork
public import SpectralRegularisation.Implementation.RootBatchOpenSelectedSceneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalDecoder NLANaturalIndexCode
def targetLabelAddress (a:MachineState):ℕ:=a.indices 184205+2*a.indices 143010
def readTargetLabel:Program:=[.indexAdd 184240 143010 143010 1,.indexAdd 184240 184205 184240 2,.read 0 184240 3,.halt]
def readTargetLabelState (a:MachineState):MachineState:={a with
  pc:=3
  indices:=Function.update a.indices 184240 (targetLabelAddress a)
  registers:=Function.update a.registers 0 (a.memory (targetLabelAddress a))}
def saveTargetLabelArgs:List Assignment:=[.literal 184241 0,.add 184200 1 184241]
def decodeTargetLabel:=sequenceProgram readTargetLabel (sequenceProgram decoderProgram (program saveTargetLabelArgs))
theorem read_actual_target_ordinal (a:MachineState) (pc:a.pc=0) (i:ℕ) (word:a.memory (targetLabelAddress a)=(i:ℝ)):
    ∃ t f,execute decodeTargetLabel t a=some f ∧ Halted decodeTargetLabel f ∧ t≤11*Nat.clog 2 (i+1)+16 ∧ f.indices 184200=i ∧
      f.memory=a.memory ∧ (∀ k,5≤k → k≠184240 → k≠184241 → k≠184200 → f.indices k=a.indices k) ∧
      ∀ k,4≤k → f.registers k=a.registers k:=by
  let b:=readTargetLabelState a
  have exec:execute readTargetLabel 3 a=some b:=by simp [readTargetLabel,b,readTargetLabelState,execute,step,pc,targetLabelAddress,two_mul]
  have hb:Halted readTargetLabel b:=rfl
  let c:={b with pc:=0}
  have val:c.registers 0=(i:ℝ):=by simpa [b,c,readTargetLabelState] using word
  obtain ⟨v,g,run,hg,_,vc,index,_,_,_,mem,ix,re⟩:=decoderProgram_correct i c rfl val
  let d:={g with pc:=0}
  obtain ⟨ex,hh,_⟩:=program_correct saveTargetLabelArgs d rfl
  let f:=NLANaturalIndexCode.run saveTargetLabelArgs d
  have ptr:f.indices 184200=i:=by simp [f,d,saveTargetLabelArgs,NLANaturalIndexCode.run,applyAssignment,value,destination,index]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ exec hb (execute_sequence _ _ _ _ _ _ _ run hg ex),halted_sequence _ _ _ (halted_sequence _ _ _ hh),?_,ptr,(run_memory _ _).trans mem,?_,?_⟩
  · change 3+1+(v+1+2)≤_;omega
  · intro k hi n0 n1 n2
    have up:f.indices k=g.indices k:=by simp [f,d,saveTargetLabelArgs,NLANaturalIndexCode.run,applyAssignment,value,destination,Function.update_of_ne n1,Function.update_of_ne n2]
    exact up.trans ((ix k hi).trans (by simp [c,b,readTargetLabelState,Function.update_of_ne n0]))
  · intro k hi;exact (congrFun (run_reals saveTargetLabelArgs d) k).trans ((re k hi).trans (by simp [c,b,readTargetLabelState,Function.update_of_ne (show k≠0 by omega)]))
end NLARootBatch.Packed
end
