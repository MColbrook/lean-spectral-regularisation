module

public import SpectralRegularisation.Implementation.RootBatchQRCompleteDigitScanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence
def finishDigitColumn : Program:=[.indexAdd 178020 178006 178003 1,.write 178020 178016 2,.halt]
def finishedDigitColumn (a : MachineState) : MachineState:=
  {a with
    pc:=2
    indices:=Function.update a.indices 178020 (a.indices 178006+a.indices 178003)
    memory:=Function.update a.memory (a.indices 178006+a.indices 178003) (a.registers 178016)}
def extendOnePlane (adj : Bool):=sequenceProgram (qrDigitScan adj) finishDigitColumn

theorem extend_one_plane (a : MachineState) (pc : a.pc=0) (adj : Bool) (N : ℕ)
    (start : a.indices 178010=0) (dim : a.indices 178000=N) (unit : a.indices 178001=1)
    (apart : a.indices 178002+N≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178002) :
    ∃ t f,execute (extendOnePlane adj) t a=some f ∧ Halted (extendOnePlane adj) f ∧ t≤13*N+4 ∧
      f.memory=Function.update (addBlockPrefix a.memory (a.indices 178004) N (qrChange a adj))
        (a.indices 178006+a.indices 178003) (a.registers 178016+∑ i∈Finset.range N,qrTerm a adj i) ∧
      (∀ k,k<178020 → k≠178010 → f.indices k=a.indices k) ∧
      (∀ k,k<178016 → f.registers k=a.registers k) :=by
  obtain ⟨s,g,go,hg,clk,_,words,acc,_,port,reg⟩:=scan_qr_digits a pc adj N start dim unit apart
  let c:={g with pc:=0}
  have en : execute finishDigitColumn 2 c=some (finishedDigitColumn c):=by simp [execute,step,finishDigitColumn,finishedDigitColumn,c]
  have halt : Halted finishDigitColumn (finishedDigitColumn c):=rfl
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hg en,halted_sequence _ _ _ halt,by omega,?_,?_,?_⟩
  · change Function.update g.memory (g.indices 178006+g.indices 178003) (g.registers 178016)=_
    rw [words,acc,port _ (by decide) (by decide),port _ (by decide) (by decide)]
  · intro k hk h;change Function.update g.indices 178020 _ k=_
    rw [Function.update_of_ne (show k≠178020 by omega)];exact port k hk h
  · exact reg
end NLARootBatch.Packed
end
