module

public import SpectralRegularisation.Implementation.RootBatchPhysicalFarRowWork
public import SpectralRegularisation.Implementation.RootBatchHybridGroupLoopWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANodewiseQuotient NLANaturalIndexCode NLARealRegisterFrames

def assemblyArgs : List Assignment := [
  .literal 132655 4,.literal 132656 2,.add 132657 132700 132701,.mul 132658 132655 132657,.sub 132659 31 132658,
  .add 132660 132659 132700,.add 131610 132660 132752,.add 131611 131610 132657,
  .add 131612 131611 132657,.add 131613 131612 132657,.mul 132661 132656 132752,.add 15 31 132661]
def assemblyOut (s : MachineState) := s.indices 31+2*s.indices 132752
def packedNumber (s : MachineState) : ℂ:=⟨s.memory (farProductAddr s 0)-s.memory (farProductAddr s 1),
  s.memory (farProductAddr s 2)+s.memory (farProductAddr s 3)⟩
def blockScale : Program := [.mul 6 132799 4 1,.mul 7 132799 5 2,.write 15 6 3,.write 131614 7 4,.halt]
def scaledPair (a : MachineState) : MachineState :=
  let re:=a.registers 132799*a.registers 4
  let im:=a.registers 132799*a.registers 5
  {a with
    pc:=4
    registers:=Function.update (Function.update a.registers 6 re) 7 im
    memory:=Function.update (Function.update a.memory (a.indices 15) re) (a.indices 131614) im}
def assembleRow := sequenceProgram (program assemblyArgs) (sequenceProgram combineProducts blockScale)

theorem assemble_row (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute assembleRow 28 a=some f ∧ Halted assembleRow f ∧
      complexWord f.memory (assemblyOut a)=(a.registers 132799:ℂ)*packedNumber a ∧
      (∀ x,x≠assemblyOut a → x≠assemblyOut a+1 → f.memory x=a.memory x) := by
  obtain ⟨prep,h,_⟩:=program_correct assemblyArgs a pc
  let c:={run assemblyArgs a with pc:=0}
  have port : ∀ k : Fin 4,c.indices (131610+k.val)=farProductAddr a k.val:=by
    intro k;fin_cases k <;> simp [c,assemblyArgs,run,applyAssignment,destination,value,farProductAddr,farRowBase] <;> ring
  have block : c.indices 15=assemblyOut a:=by simp [c,assemblyArgs,run,applyAssignment,destination,value,assemblyOut]
  have mem : c.memory=a.memory:=run_memory _ _
  have scal : c.registers=a.registers:=run_reals _ _
  have component (k : Fin 4) : fourWord c k.val=a.memory (farProductAddr a k.val):=by unfold fourWord;rw [port,mem]
  have realVal : numeratorWord c=packedNumber a:=by
    apply Complex.ext
    · change fourWord c (0:Fin 4).val-fourWord c (1:Fin 4).val=_;rw [component,component];rfl
    · change fourWord c (2:Fin 4).val+fourWord c (3:Fin 4).val=_;rw [component,component];rfl
  obtain ⟨combine,stop,_,keep⟩:=combine_words c rfl
  let b:={combined c with pc:=0}
  have exec : execute blockScale 4 b=some (scaledPair b):=by simp [execute,step,blockScale,scaledPair,b]
  have bh : Halted blockScale (scaledPair b):=rfl
  have mid:=execute_sequence _ _ _ _ _ _ _ combine stop exec
  have hh:=halted_sequence combineProducts blockScale _ bh
  have addr : b.indices 15=assemblyOut a:=by simp [b,combined,block]
  have adj : b.indices 131614=assemblyOut a+1:=by simp [b,combined,block]
  have cb : b.registers 132799=a.registers 132799:=by simp [b,combined,fourLoaded,scal]
  have va : b.registers 4=(packedNumber a).re:=by simp [b,combined,realVal]
  have vb : b.registers 5=(packedNumber a).im:=by simp [b,combined,realVal]
  refine ⟨_,execute_sequence _ _ _ _ _ _ _ prep h mid,halted_sequence _ _ _ hh,?_,?_⟩
  · change complexWord (scaledPair b).memory (assemblyOut a)=_
    apply Complex.ext <;> simp [complexWord,scaledPair,addr,adj,cb,va,vb,Complex.mul_re,Complex.mul_im]
  · intro x first second
    change (scaledPair b).memory x=_
    rw [show (scaledPair b).memory x=b.memory x by simp [scaledPair,addr,adj,Function.update_of_ne first,Function.update_of_ne second]]
    exact (keep x (by rw [block];omega)).trans (congrFun mem x)

theorem assembly_registers {a f : MachineState} {t : ℕ} (ex : execute assembleRow t a=some f) :
    f.indices 31=a.indices 31 ∧ (∀ q : ℕ, 132700 ≤ q → f.indices q=a.indices q) ∧
      (∀ q : ℕ, 132700 ≤ q → f.registers q=a.registers q) := by
  refine ⟨execute_keeps_index _ _ _ _ _ (by unfold programKeepsIndex;decide +kernel) ex,?_,?_⟩
  · apply execute_keeps_large_indices _ _ _ _ _ _ ex;unfold programIndexWritesBelow;decide +kernel
  · apply execute_keeps_large_reals _ _ _ _ _ _ ex;unfold programRealWritesBelow;decide +kernel
end NLARootBatch.Packed
end
