module

public import SpectralRegularisation.Implementation.PhaseWeightPadCallsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightArguments
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseWeightProgram
open NLAPhaseWeightCode NLAPhaseWeightLayout NLAPhaseWeightMetadata NLAPhaseWeightPadCalls

theorem taylor_pad_values (radix K source A B : ℕ) (s : MachineState) (h : Cache radix K source A B s) :
    (run taylorPadAssignments s).indices 0=padCount K A ∧
      (run taylorPadAssignments s).indices 1=taylorCount A ∧
      (run taylorPadAssignments s).indices 16=B ∧
      (run taylorPadAssignments s).indices 17=taylorPad K A B := by
  simp [taylorPadAssignments,run,applyAssignment,value,destination,h.padded,h.taylor,h.arena,h.taylor_pad,h.zero]

theorem product_values (radix K source A B : ℕ) (s : MachineState) (h : Cache radix K source A B s) :
    (run productAssignments s).indices 0=padCount K A ∧
      (run productAssignments s).indices 15=gPad A B ∧
      (run productAssignments s).indices 16=taylorPad K A B ∧
      (run productAssignments s).indices 17=productBase K A B ∧
      (run productAssignments s).indices 18=scratchBase K A B := by
  simp [productAssignments,run,applyAssignment,value,destination,h.padded,h.g_pad,h.taylor_pad,
    h.product,h.scratch,h.zero]

theorem return_values (radix K source A B : ℕ) (s : MachineState) (h : Cache radix K source A B s) :
    (run returnAssignments s).indices 0=outputCount K A ∧
      (run returnAssignments s).indices 15=productBase K A B ∧
      (run returnAssignments s).indices 17=workspaceEnd radix K A B ∧
      (run returnAssignments s).indices 19=A := by
  simp [returnAssignments,run,applyAssignment,value,destination,h.output_count,h.product,h.front,h.budget,h.zero]

theorem taylor_arguments_call (radix K source A B : ℕ) (s : MachineState)
    (hp : s.pc=address radix 4) (h : Cache radix K source A B s) :
    let f:=prepared radix 5 taylorPadAssignments s
    execute (weightProgram radix) 5 s=some f ∧ f.pc=address radix 5 ∧
      Cache radix K source A B f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      f.indices 0=padCount K A ∧ f.indices 1=taylorCount A ∧ f.indices 16=B ∧
      f.indices 17=taylorPad K A B := by
  dsimp only
  have he:=assignments_call radix 4 5 taylorPadAssignments (by decide) rfl s hp
  have hcache:=cache_transfer radix K source A B s {s with pc:=0} h (by intro i hi;rfl)
  obtain ⟨h0,h1,h16,h17⟩:=taylor_pad_values radix K source A B {s with pc:=0} hcache
  exact ⟨by simpa only [taylorPadAssignments_length] using he,rfl,
    prepared_cache radix 5 K source A B taylorPadAssignments s h (by simp [taylorPadAssignments,destination]),
    prepared_memory _ _ _ _,prepared_reals _ _ _ _,h0,h1,h16,h17⟩

theorem product_arguments_call (radix K source A B : ℕ) (s : MachineState)
    (hp : s.pc=address radix 6) (h : Cache radix K source A B s) :
    let f:=prepared radix 7 productAssignments s
    execute (weightProgram radix) 6 s=some f ∧ f.pc=address radix 7 ∧
      Cache radix K source A B f ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      f.indices 0=padCount K A ∧ f.indices 15=gPad A B ∧ f.indices 16=taylorPad K A B ∧
      f.indices 17=productBase K A B ∧ f.indices 18=scratchBase K A B := by
  dsimp only
  have he:=assignments_call radix 6 7 productAssignments (by decide) rfl s hp
  have hcache:=cache_transfer radix K source A B s {s with pc:=0} h (by intro i hi;rfl)
  obtain ⟨h0,h15,h16,h17,h18⟩:=product_values radix K source A B {s with pc:=0} hcache
  exact ⟨by simpa only [productAssignments_length] using he,rfl,
    prepared_cache radix 7 K source A B productAssignments s h (by simp [productAssignments,destination]),
    prepared_memory _ _ _ _,prepared_reals _ _ _ _,h0,h15,h16,h17,h18⟩

end NLAPhaseWeightArguments
