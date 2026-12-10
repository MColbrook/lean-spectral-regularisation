module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork
public import SpectralRegularisation.Implementation.RootBatchMomentPackedPrecisionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLANaturalCeilLog

def gramLogArgs:List Assignment:=[.literal 186229 2,.mul 105 180000 186229]
def gramBitsArgs:List Assignment:=[.literal 186229 20,.mul 186202 100 186229,.add 186202 186202 186203,
  .literal 186229 64,.add 186202 186202 186229]
def installGramBits:=sequenceProgram (program gramLogArgs) (sequenceProgram ceilLogProgram (program gramBitsArgs))

/-- Compute the actual product precision p+20 ceil(log₂(2n))+64 from integer input words. -/
theorem gram_bits_from_words (s:MachineState) (pc:s.pc=0) (n p:ℕ)
    (dim:s.indices 180000=n) (requested:s.indices 186203=p):
    ∃ f,execute installGramBits (3*Nat.clog 2 (2*n)+14) s=some f ∧ Halted installGramBits f ∧
      f.indices 186202=momentPackingBits n p ∧ f.indices 31=s.indices 31 ∧ f.memory=s.memory ∧
      f.registers=s.registers ∧ (∀ i : ℕ, 178000 ≤ i → i≠186202 → i≠186229 → f.indices i=s.indices i):=by
  obtain ⟨first,hf,_⟩:=program_correct gramLogArgs s pc
  let a:MachineState:={run gramLogArgs s with pc:=0}
  have ar:a.indices 105=2*n:=by simp [a,run,gramLogArgs,applyAssignment,destination,value,dim,Nat.mul_comm]
  obtain ⟨g,eg,hg,_,lg,_,_,_,_,_,_,mem,reals,ix⟩:=ceilLogProgram_correct (2*n) a rfl ar
  let c:MachineState:={g with pc:=0}
  obtain ⟨last,hl,_⟩:=program_correct gramBitsArgs c rfl
  have top:g.indices 31=s.indices 31:=(ix _ (by decide) (by decide) (by decide) (by decide)).trans (by
    simp [a,run,gramLogArgs,applyAssignment,destination,value])
  have mid (i:ℕ)(hi : 178000 ≤ i)(outside:i≠186229):g.indices i=s.indices i:=by
    apply (ix _ (by omega) (by omega) (by omega) (by omega)).trans
    change (run gramLogArgs s).indices i=s.indices i
    apply run_index_outside;intro z hz eq
    have none:i∉gramLogArgs.map destination:=by simp [gramLogArgs,destination];omega
    exact none (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
  have bits:c.indices 100=Nat.clog 2 (2*n):=lg
  have target:c.indices 186203=p:=(mid _ (by decide) (by decide)).trans requested
  have go:=execute_sequence _ _ _ _ _ _ _ first hf (execute_sequence _ _ _ _ _ _ _ eg hg last)
  change execute installGramBits (2+1+(3*Nat.clog 2 (2*n)+5+1+5)) s=_ at go
  rw [show 2+1+(3*Nat.clog 2 (2*n)+5+1+5)=3*Nat.clog 2 (2*n)+14 by omega] at go
  refine ⟨_,go,halted_sequence _ _ _ (halted_sequence _ _ _ hl),?_,?_,
    (run_memory gramBitsArgs c).trans (mem.trans (run_memory gramLogArgs s)),
    (run_reals gramBitsArgs c).trans (reals.trans (run_reals gramLogArgs s)),?_⟩
  · change (run gramBitsArgs c).indices 186202=momentPackingBits n p
    simp [run,gramBitsArgs,applyAssignment,destination,value,bits,target,momentPackingBits,Nat.mul_comm,Nat.add_comm,Nat.add_left_comm]
  · exact (by apply run_index_outside;decide +kernel : (run gramBitsArgs c).indices 31=c.indices 31).trans top
  · intro i hi o1 o2
    apply (run_index_outside gramBitsArgs c i ?_).trans (mid i hi o2)
    intro z hz eq
    have outside:i∉gramBitsArgs.map destination:=by simp [gramBitsArgs,destination];omega
    exact outside (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
end NLARootBatch.MomentConstruction
end
