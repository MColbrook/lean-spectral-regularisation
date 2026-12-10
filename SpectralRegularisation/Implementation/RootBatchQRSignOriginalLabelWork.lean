module

public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.RootBatchQRSignGroupSetupWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalDecoder NLABalancedRecoveryStageSequence
/-- Read the original label field of the current sorted row. -/
def signReadOriginal : Program:=[.indexAdd 179020 179010 179011 1,.indexLiteral 179021 3 2,.indexMul 179020 179020 179021 3,
  .indexAdd 179020 179012 179020 4,.indexLiteral 179021 1 5,.indexAdd 179020 179020 179021 6,.read 0 179020 7,.halt]
def signOriginalAddress (s : MachineState):ℕ:=s.indices 179012+(s.indices 179010+s.indices 179011)*3+1
def signOriginalReadState (s : MachineState):MachineState:=
  {s with
    pc:=7
    indices:=Function.update (Function.update s.indices 179021 1) 179020 (signOriginalAddress s)
    registers:=Function.update s.registers 0 (s.memory (signOriginalAddress s))}
def decodeSignOriginal:=sequenceProgram signReadOriginal decoderProgram

theorem decode_sign_original (a : MachineState) (pc : a.pc=0) (label : ℕ) (word : a.memory (signOriginalAddress a)=(label:ℝ)) :
    ∃ t f,execute decodeSignOriginal t a=some f ∧ Halted decodeSignOriginal f ∧ t≤17+11*Nat.clog 2 (label+1) ∧
      f.indices 1=label ∧ f.memory=a.memory ∧ (∀ k,5≤k → k≠179020 → k≠179021 → f.indices k=a.indices k) ∧
      ∀ k,4≤k → f.registers k=a.registers k:=by
  let g:=signOriginalReadState a
  have ex : execute signReadOriginal 7 a=some g:=by
    simp [execute,step,pc,signReadOriginal,g,signOriginalReadState,signOriginalAddress,Function.update_apply]
    funext i;by_cases h : i=179020 <;> by_cases q : i=179021 <;> simp [h,q]
  have hh : Halted signReadOriginal g:=rfl
  let c:={g with pc:=0}
  have val : c.registers 0=(label:ℝ):=by simpa [c,g,signOriginalReadState] using word
  obtain ⟨u,f,go,hs,_,ct,idx,_,_,_,mem,ix,re⟩:=decoderProgram_correct label c rfl val
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hh go,halted_sequence _ _ _ hs,by omega,idx,mem,?_,?_⟩
  · intro k hk one two;exact (ix _ hk).trans (by simp [c,g,signOriginalReadState,Function.update_of_ne one,Function.update_of_ne two])
  · intro k hk;exact (re _ hk).trans (by simp [c,g,signOriginalReadState,Function.update_of_ne (show k≠0 by omega)])
end NLARootBatch.Packed
end
