module

public import SpectralRegularisation.Implementation.PhaseWeightArgumentsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAPhaseWeightReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAPhaseWeightProgram NLAPhaseWeightCode
open NLAPhaseWeightLayout NLAPhaseWeightMetadata NLAPhaseWeightArguments

theorem return_correct (radix K source A B : ℕ) (s : MachineState)
    (hp : s.pc=address radix 8) (h : Cache radix K source A B s) :
    ∃ f,execute (weightProgram radix) 4 s=some f ∧ Halted (weightProgram radix) f ∧
      f.pc=address radix 8+4 ∧ f.indices 0=outputCount K A ∧ f.indices 15=productBase K A B ∧
      f.indices 17=workspaceEnd radix K A B ∧ f.indices 19=A ∧
      f.memory=s.memory ∧ f.registers=s.registers ∧
      (∀ i : ℕ, 40100 ≤ i → f.indices i=s.indices i) := by
  let initial : MachineState:={s with pc:=0}
  let f:=relocateState (beforeBlocks radix 8).length (run returnAssignments initial)
  obtain ⟨he,hh,hpf⟩:=program_correct returnAssignments initial rfl
  have he':execute (program returnAssignments) 4 initial=some (run returnAssignments initial) := by
    simpa only [returnAssignments_length] using he
  have hstart : relocateState (beforeBlocks radix 8).length initial=s := by
    cases s;simp_all only [initial,relocateState,beforeBlocks_length radix 8 (by decide),Nat.add_zero]
  have hprog : weightProgram radix=embedProgram (beforeBlocks radix 8) (program returnAssignments) [] .halt := by
    rw [as_return];simp [embedProgram,beforeBlocks_length radix 8 (by decide)]
  have hc:=embedProgram_execute (beforeBlocks radix 8) (program returnAssignments) [] .halt 4 initial
    (run returnAssignments initial) he'
  rw [hstart,←hprog] at hc
  have hfpc : f.pc=address radix 8+4 := by
    simp [f,relocateState,run_pc,initial,beforeBlocks_length radix 8 (by decide),returnAssignments_length]
  obtain ⟨h0,h15,h17,h19⟩:=return_values radix K source A B initial
    (cache_transfer radix K source A B s initial h (by intro i hi;rfl))
  refine ⟨f,hc,program_halted radix f hfpc,hfpc,h0,h15,h17,h19,run_memory _ _,run_reals _ _,?_⟩
  intro i hi
  change (run returnAssignments initial).indices i=initial.indices i
  apply run_index_outside
  intro a ha
  have hw : ∀ a∈returnAssignments,destination a<40000 := by simp [returnAssignments,destination]
  have hb:=hw a ha
  omega

end NLAPhaseWeightReturn
