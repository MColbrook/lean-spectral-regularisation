module

public import SpectralRegularisation.Implementation.RootSeedAllocatedProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedAllocatedMachine
open DeterministicSpectralRegularisation NLANaturalIndexCode

theorem allocator_execute (s : MachineState) (hpc : s.pc=0) :
    execute allocatorProgram 13 s=some (run allocatorAssignments s) ∧
      Halted allocatorProgram (run allocatorAssignments s) :=by
  have h:=program_correct allocatorAssignments s hpc
  exact ⟨h.1,h.2.1⟩

theorem allocator_values (s : MachineState) :
    (run allocatorAssignments s).indices 0=s.indices 0 ∧
    (run allocatorAssignments s).indices 15=s.indices 15 ∧
    (run allocatorAssignments s).indices 16=s.indices 15+matrixSpan s ∧
    (run allocatorAssignments s).indices 17=s.indices 15+2*matrixSpan s ∧
    (run allocatorAssignments s).indices 18=s.indices 15+3*matrixSpan s ∧
    (run allocatorAssignments s).indices 19=s.indices 15+4*matrixSpan s ∧
    (run allocatorAssignments s).indices 20=s.indices 15+5*matrixSpan s ∧
    (run allocatorAssignments s).indices 21=s.indices 15+6*matrixSpan s ∧
    (run allocatorAssignments s).indices 22=s.indices 15+6*matrixSpan s+vectorSpan s ∧
    (run allocatorAssignments s).indices 23=s.indices 15+6*matrixSpan s+2*vectorSpan s ∧
    (run allocatorAssignments s).indices 24=s.indices 15+7*matrixSpan s+2*vectorSpan s :=by
  simp [allocatorAssignments,run,applyAssignment,destination,value,matrixSpan,vectorSpan] <;> ring_nf <;> simp

theorem allocator_layout (s : MachineState) (hn : 2 ≤ s.indices 0) :
    NLARootSeedBasisMachine.Layout {run allocatorAssignments s with pc:=0} :=by
  obtain ⟨h0,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24⟩:=allocator_values s
  constructor
  · simpa only [h0] using hn
  · simp only [h0,h15,h16,matrixSpan];omega
  · simp only [h0,h16,h17,matrixSpan];omega
  · simp only [h0,h17,h18,matrixSpan];omega
  · simp only [h0,h18,h19,matrixSpan];omega
  · simp only [h0,h19,h20,matrixSpan];omega
  · simp only [h0,h20,h21,matrixSpan];omega
  · simp only [h0,h21,h22,matrixSpan,vectorSpan];omega
  · simp only [h0,h22,h23,matrixSpan,vectorSpan];omega
  · simp only [h0,h23,h24,matrixSpan,vectorSpan];omega

theorem allocator_high (s : MachineState) (k : ℕ) (hk : 65300 ≤ k) :
    (run allocatorAssignments s).indices k=s.indices k :=by
  apply run_index_outside
  have hd : ∀a ∈ allocatorAssignments, destination a ≤ 65202 :=by
    simp [allocatorAssignments,destination]
  intro a ha heq
  have hDest:=hd a ha
  omega

end NLARootSeedAllocatedMachine
end
