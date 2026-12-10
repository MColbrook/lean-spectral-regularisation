module

public import SpectralRegularisation.Implementation.NaturalDecoderWork
public import SpectralRegularisation.Implementation.RootBatchInstallTriangularDescriptorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLANaturalDecoder

def addressField (offset : ℕ) : List Assignment:=[.literal 132602 offset,.add 5 133005 132602]
def publishField (dest : ℕ) : List Assignment:=[.literal 132602 0,.add dest 1 132602]
def readNaturalField (offset dest : ℕ) := sequenceProgram (program (addressField offset))
  (sequenceProgram wordDecoderProgram (program (publishField dest)))

/-- Cached physical descriptors are real RAM words. Reuse the existing binary
natural decoder, including its logarithmic clock, for every index-valued
field. It uses only the instruction set of the reviewed Challenge. -/
theorem decode_natural_field (a : MachineState) (pc : a.pc=0) (off dst q : ℕ) (large : 132700≤dst)
    (word : a.memory (a.indices 133005+off)=(q:ℝ)) :
    ∃ t f,execute (readNaturalField off dst) t a=some f ∧ Halted (readNaturalField off dst) f ∧
      t≤11*Nat.clog 2 (q+1)+16 ∧ f.indices dst=q ∧ f.memory=a.memory ∧
      (∀ k,132700≤k → k≠dst → f.indices k=a.indices k) ∧
      (∀ k,132700≤k → f.registers k=a.registers k) ∧ f.indices 31=a.indices 31 := by
  obtain ⟨ex,hh,_⟩:=NLANaturalIndexCode.program_correct (addressField off) a pc
  let c:={run (addressField off) a with pc:=0}
  have ptr : c.indices 5=a.indices 133005+off:=by simp [c,run,addressField,applyAssignment,destination,value]
  have old : c.memory=a.memory:=run_memory _ _
  obtain ⟨t,g,dec,hd,_,delay,out,_,_,_,mem,ix,reg⟩:=wordDecoderProgram_correct q c rfl (by rw [ptr,old];exact word)
  let s:={g with pc:=0}
  obtain ⟨pub,hp,_⟩:=NLANaturalIndexCode.program_correct (publishField dst) s rfl
  let f:=run (publishField dst) s
  have joined:=execute_sequence _ _ _ _ _ _ _ dec hd pub
  have stop:=halted_sequence wordDecoderProgram (program (publishField dst)) _ hp
  have memory : f.memory=a.memory:=(run_memory _ _).trans (mem.trans old)
  have high (k : ℕ) (hk : 132700≤k) (diff : k≠dst) : f.indices k=a.indices k:=by
    have fresh : k≠132602:=by omega
    have five : k≠5:=by omega
    have before : c.indices k=a.indices k:=by simp [c,run,addressField,applyAssignment,destination,value,Function.update_of_ne five,Function.update_of_ne fresh]
    have after : f.indices k=g.indices k:=by simp [f,s,run,publishField,applyAssignment,destination,value,Function.update_of_ne diff,Function.update_of_ne fresh]
    exact after.trans ((ix k (by omega)).trans before)
  have outstate : f.indices dst=q:=by simp [f,s,run,publishField,applyAssignment,destination,value,out]
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hh joined,halted_sequence _ _ _ stop,?_,outstate,memory,high,?_,?_⟩
  · change 2+1+(t+1+2)≤_;omega
  · intro k hk;exact (congrFun (run_reals (publishField dst) s) k).trans ((reg k (by omega)).trans (congrFun (run_reals (addressField off) a) k))
  · have ne : 31≠dst:=by omega
    have top : f.indices 31=g.indices 31:=by simp [f,s,run,publishField,applyAssignment,destination,value,Function.update_of_ne ne]
    have oldTop : c.indices 31=a.indices 31:=by simp [c,run,addressField,applyAssignment,destination,value]
    exact top.trans ((ix _ (by decide)).trans oldTop)
end NLARootBatch.Packed
end
