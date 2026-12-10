module

/- Attributed source port of CauchyDenseReturnStageWork; original pinned source SHA256 96469d6a850bb92f8aced0dfa67b1401d0e9027179b1588b88d7de3e9f0ca60f. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientCauchyDenseProgramWork

@[expose] public section

namespace NLAFFTClientCauchyDenseReturnStage
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLACauchyDenseLayout NLACauchyDenseSetup NLAFFTClientCauchyDenseArguments

theorem return_high (s : MachineState) (i : ℕ) (hi : 50000 ≤ i) :
 (run NLAFFTClientCauchyDenseProgram.returnAssignments s).indices i=s.indices i := by
 apply run_index_outside
 intro a ha
 have hd : ∀ x∈NLAFFTClientCauchyDenseProgram.returnAssignments,destination x<50000 := by
  simp [NLAFFTClientCauchyDenseProgram.returnAssignments,destination]
 have h:=hd a ha
 omega

theorem return_values (n w r a b U V B output base : ℕ) (s : MachineState)
 (h : Cached n w r a b U V B output base s) :
 (run NLAFFTClientCauchyDenseProgram.returnAssignments s).indices 0=n ∧
 (run NLAFFTClientCauchyDenseProgram.returnAssignments s).indices 1=r ∧
 (run NLAFFTClientCauchyDenseProgram.returnAssignments s).indices 15=output ∧
 (run NLAFFTClientCauchyDenseProgram.returnAssignments s).indices 16=output+2*(n*r) ∧
 (run NLAFFTClientCauchyDenseProgram.returnAssignments s).indices 17=stageArena n w r base := by
 simp [NLAFFTClientCauchyDenseProgram.returnAssignments,run,applyAssignment,destination,value,
  h.count,h.rhsCount,h.outputBase,h.zero,h.two,h.arena,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]

theorem returnProgram_correct (n w r a b U V B output base : ℕ) (s : MachineState)
 (hp : s.pc=0) (h : Cached n w r a b U V B output base s) :
 ∃ t,execute (program NLAFFTClientCauchyDenseProgram.returnAssignments) 7 s=some t ∧
 Halted (program NLAFFTClientCauchyDenseProgram.returnAssignments) t ∧
 Cached n w r a b U V B output base t ∧ t.indices 0=n ∧ t.indices 1=r ∧
 t.indices 15=output ∧ t.indices 16=output+2*(n*r) ∧ t.indices 17=stageArena n w r base ∧
 t.memory=s.memory ∧ t.registers=s.registers ∧ (∀ i,50000 ≤ i → t.indices i=s.indices i) := by
 obtain ⟨he,hh,_⟩:=program_correct NLAFFTClientCauchyDenseProgram.returnAssignments s hp
 obtain ⟨h0,h1,h15,h16,h17⟩:=return_values n w r a b U V B output base s h
 have hc:=cached_transfer n w r a b U V B output base s (run NLAFFTClientCauchyDenseProgram.returnAssignments s) h (return_high s)
 exact ⟨run NLAFFTClientCauchyDenseProgram.returnAssignments s,he,hh,hc,h0,h1,h15,h16,h17,
  run_memory _ _,run_reals _ _,return_high s⟩

end NLAFFTClientCauchyDenseReturnStage
