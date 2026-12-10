module

public import SpectralRegularisation.Implementation.NaturalCeilLogWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FinalQ
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLANaturalCeilLog

def finalBits (n : ℕ) : ℕ := 4*Nat.clog 2 (2*n)

theorem final_bits_budget (n : ℕ) : (2*n)^4 ≤ 2^(finalBits n) := by
  have before := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) (2*n)
  simpa [finalBits,←pow_mul,Nat.mul_comm] using Nat.pow_le_pow_left before 4

def startFinalBits : List Assignment := [.literal 183052 2,.mul 105 180000 183052]
def finishFinalBits : List Assignment := [
  .literal 183052 4,.mul 132702 100 183052,.literal 183052 0,.add 132852 180000 183052,
  .add 132853 180000 183052,.add 132810 180000 183052,.add 132854 133023 183052]
def installFinalBits := sequenceProgram (program startFinalBits) (sequenceProgram ceilLogProgram (program finishFinalBits))

theorem install_final_bits (a : MachineState) (pc : a.pc=0) (n : ℕ) (dim : a.indices 180000=n) :
    ∃ f,execute installFinalBits (3*Nat.clog 2 (2*n)+16) a=some f ∧ Halted installFinalBits f ∧
      f.indices 132702=finalBits n ∧ f.indices 132852=n ∧ f.indices 132853=n ∧ f.indices 132810=n ∧
      f.indices 132854=a.indices 133023 ∧ f.indices 31=a.indices 31 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ k,183053≤k → f.indices k=a.indices k) := by
  obtain ⟨go,hh,_⟩:=program_correct startFinalBits a pc
  let s:MachineState:={run startFinalBits a with pc:=0}
  have arg:s.indices 105=2*n:=by simp [s,run,startFinalBits,applyAssignment,destination,value,dim,Nat.mul_comm]
  obtain ⟨g,eg,hg,_,log,_,_,_,_,_,_,mem,reals,ix⟩:=ceilLogProgram_correct (2*n) s rfl arg
  let c:MachineState:={g with pc:=0}
  obtain ⟨last,hl,_⟩:=program_correct finishFinalBits c rfl
  let f:=run finishFinalBits c
  have startKeep(k:ℕ)(ne:k≠105)(other:k≠183052):s.indices k=a.indices k:=by
    simp [s,run,startFinalBits,applyAssignment,destination,value,Function.update_of_ne ne,Function.update_of_ne other]
  have mid(k:ℕ)(h:k≠100 ∧ k≠102 ∧ k≠103 ∧ k≠104 ∧ k≠105 ∧ k≠183052):g.indices k=a.indices k:=
    (ix k h.1 h.2.1 h.2.2.1 h.2.2.2.1).trans (startKeep k h.2.2.2.2.1 h.2.2.2.2.2)
  have cdim:c.indices 180000=n:=(mid _ (by decide)).trans dim
  have addr:c.indices 133023=a.indices 133023:=mid _ (by decide)
  have ret:=execute_sequence _ _ _ _ _ _ _ eg hg last
  have ex:=execute_sequence _ _ _ _ _ _ _ go hh ret
  change execute installFinalBits (2+1+(3*Nat.clog 2 (2*n)+5+1+7)) a=_ at ex
  rw [show 2+1+(3*Nat.clog 2 (2*n)+5+1+7)=3*Nat.clog 2 (2*n)+16 by omega] at ex
  have bits:c.indices 100=Nat.clog 2 (2*n):=log
  refine ⟨_,ex,halted_sequence _ _ _ (halted_sequence _ _ _ hl),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · change f.indices 132702=finalBits n
    simp [f,run,finishFinalBits,applyAssignment,destination,value,bits,finalBits,Nat.mul_comm]
  · change f.indices 132852=n
    simp [f,run,finishFinalBits,applyAssignment,destination,value,cdim]
  · change f.indices 132853=n
    simp [f,run,finishFinalBits,applyAssignment,destination,value,cdim]
  · change f.indices 132810=n
    simp [f,run,finishFinalBits,applyAssignment,destination,value,cdim]
  · change f.indices 132854=_
    simp [f,run,finishFinalBits,applyAssignment,destination,value,addr]
  · change f.indices 31=_
    exact (by apply run_index_outside;decide +kernel : f.indices 31=c.indices 31).trans (mid _ (by decide))
  · exact (run_memory _ _).trans (mem.trans (run_memory _ _))
  · exact (run_reals _ _).trans (reals.trans (run_reals _ _))
  · intro k hk
    apply (run_index_outside finishFinalBits c k ?_).trans (mid k (by omega))
    intro e he eq
    have bounds : ∀ u∈finishFinalBits, destination u<183053:=by decide +kernel
    have := bounds e he
    omega
end NLARootBatch.FinalQ
end
