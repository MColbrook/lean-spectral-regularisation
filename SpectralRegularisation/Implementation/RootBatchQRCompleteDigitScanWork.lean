module

public import SpectralRegularisation.Implementation.RootBatchQRDigitScanStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLALocalIterationMixedMomentLoopCode NLARootBatch.Gather
theorem scan_qr_digits (a : MachineState) (pc : a.pc=0) (adj : Bool) (N : ℕ)
    (start : a.indices 178010=0) (dim : a.indices 178000=N) (unit : a.indices 178001=1)
    (apart : a.indices 178002+N≤a.indices 178004 ∨ a.indices 178004+N≤a.indices 178002) :
    ∃ t f,execute (qrDigitScan adj) t a=some f ∧ Halted (qrDigitScan adj) f ∧ t≤13*N+1 ∧
      f.indices 178010=N ∧
      f.memory=addBlockPrefix a.memory (a.indices 178004) N (qrChange a adj) ∧
      f.registers 178016=a.registers 178016+∑ i∈Finset.range N,qrTerm a adj i ∧
      f.registers 178018=a.registers 178018*a.registers 178011^N ∧
      (∀ k,k<178020 → k≠178010 → f.indices k=a.indices k) ∧ (∀ k,k<178016 → f.registers k=a.registers k) :=by
  have init : DigitProgress a a adj 0:=by refine ⟨fun _ _ _=>rfl,fun _ _=>rfl,(add_block_zero ..).symm,?_,?_⟩ <;> simp
  have body (j : ℕ) (s : MachineState) (lt : j<N) (_ : s.pc=0) (ix : s.indices 178010=j)
      (ct : s.indices 178000=N) (one : s.indices 178001=1) (cur : DigitProgress a s adj j) :
      ∃ t f,execute (qrDigitScan adj) t {s with pc:=1}=some f ∧ 13*j+t+2≤13*(j+1) ∧
        (qrDigitScan adj)[f.pc]?=some (.indexAdd 178010 178010 178001 0) ∧ f.indices 178010=j ∧
        f.indices 178000=N ∧ f.indices 178001=1 ∧ DigitProgress a (countedLoopBump f 178010 178001 0) adj (j+1):=by
    obtain ⟨t,f,r,limit,z⟩:=next_qr_digit lt ix ct one cur apart
    exact ⟨t,f,r,by omega,z⟩
  obtain ⟨t,f,go,stop,last,_,_,done,time⟩:=counted_by_cost (qrDigitScan adj) 178010 178000 178001
    0 1 ((qrSingleDigit adj).length+1) N (fun j=>13*j)
    (by decide) (by decide) (guard_at ..) (fun j s=>DigitProgress a s adj j) body N 0 a (by omega) pc start dim unit init
  exact ⟨t,f,go,code_halted _ _ _ _ _ stop,by omega,last,done.words,done.sum,done.place,done.ports,done.constants⟩
end NLARootBatch.Packed
end
