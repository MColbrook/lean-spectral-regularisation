module

public import SpectralRegularisation.Implementation.AdjugateMinorCacheWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorCopyCall
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARealRegisterFrames
open NLAAdjugateMinorProgram NLAAdjugateMinorCache

theorem copy_real_writes : programRealWritesBelow copyWordsProgram 32 := by
 simp [programRealWritesBelow,copyWordsProgram,registerDestination]

theorem copy_call (b next count source output : ℕ) (hb : b<12)
 (hBlock : block b=call b next copyWordsProgram) (s : MachineState)
 (hp : s.pc=address b) (h0 : s.indices 0=count) (h15 : s.indices 15=source)
 (h16 : s.indices 16=output) (hSeparate : source+count ≤ output) :
 ∃ ticks final,execute batchProgram ticks s=some final ∧ final.pc=address next ∧
 ticks ≤ 6*count+7 ∧
 (∀ j<count,final.memory (output+j)=s.memory (source+j)) ∧
 (∀ x,x<output ∨ output+count ≤ x → final.memory x=s.memory x) ∧
 (∀ i,7 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → final.registers i=s.registers i) := by
 let initial : MachineState:={s with pc:=0}
 obtain ⟨ticks,u,he,hh,hc,hf,hCount,hi,ht⟩:=copyWordsProgram_correct count source output initial
  rfl h0 h15 h16 (Or.inr hSeparate)
 have hExec:=execute_call b next copyWordsProgram hb hBlock s u hp ticks he hh
 have hr:=execute_keeps_large_reals copyWordsProgram 32 ticks initial u copy_real_writes he
 refine ⟨ticks+1,callResult b next u,hExec,rfl,by omega,?_,?_,?_,?_⟩
 · simpa [callResult,relocateState,initial] using hc
 · simpa [callResult,relocateState,initial] using hf
 · simpa [callResult,relocateState,initial] using hi
 · simpa [callResult,relocateState,initial] using hr

end NLAAdjugateMinorCopyCall
end
