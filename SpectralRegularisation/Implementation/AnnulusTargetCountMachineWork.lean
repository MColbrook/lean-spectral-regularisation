module

/- A fixed43-entry ordinary degree-to-target-count program. The comparison
   selects a five-step small-degree setup or the existing charged quotient
   program. Both branch halts can be relocated into one arbitrary caller. -/
public import SpectralRegularisation.Implementation.RootSplitParameterProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAAnnulusTargetCountMachine
open DeterministicSpectralRegularisation

def smallProgram : Program := [
  .indexLiteral 4409 0 1,.indexAdd 4400 0 4409 2,.indexLiteral 4401 1 3,
  .indexSub 4402 0 4401 4,.indexAdd 0 0 4401 5,.halt]

def selector : Program := [.indexLiteral 198 201 1,.indexBranchLT 0 198 2 8]
def smallCode : Program := smallProgram.map (relocateInstruction 2 .halt)
def largeCode : Program := NLARootSplitParameterProgram.parameterProgram.map (relocateInstruction 8 .halt)
def targetProgram : Program := selector++smallCode++largeCode

def selectedState (s : MachineState) : MachineState :=
  {s with
    pc:=if s.indices 0 < 201 then 2 else 8
    indices:=Function.update s.indices 198 201}

def smallState (s : MachineState) : MachineState :=
  let f := Function.update s.indices 4409 0
  let f := Function.update f 4400 (s.indices 0)
  let f := Function.update f 4401 1
  let f := Function.update f 4402 (s.indices 0-1)
  let f := Function.update f 0 (s.indices 0+1)
  {s with pc:=5,indices:=f}

theorem smallProgram_length : smallProgram.length=6 := by decide

theorem targetProgram_length : targetProgram.length=43 := by
  simp [targetProgram,selector,smallCode,largeCode,smallProgram_length,
    NLARootSplitParameterProgram.parameterProgram_size]

theorem small_embed : targetProgram=embedProgram selector smallProgram largeCode .halt := by
  simp [targetProgram,embedProgram,smallCode,selector,List.append_assoc]

theorem large_embed : targetProgram=embedProgram (selector++smallCode)
    NLARootSplitParameterProgram.parameterProgram [] .halt := by
  simp [targetProgram,embedProgram,largeCode,smallCode,selector,smallProgram_length,List.append_assoc]

theorem selector_execute (s : MachineState) (hpc : s.pc=0) :
    execute targetProgram 2 s=some (selectedState s) := by
  simp [execute,step,targetProgram,selector,selectedState,hpc]

theorem selected_frames (s : MachineState) :
    (selectedState s).memory=s.memory ∧ (selectedState s).registers=s.registers ∧
      (∀ i, i≠198 → (selectedState s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i hi
  exact Function.update_of_ne hi _ _

theorem small_execute (s : MachineState) (hpc : s.pc=0) :
    execute smallProgram 5 s=some (smallState s) := by
  simp [execute,step,smallProgram,smallState,hpc]

theorem small_halted (s : MachineState) : Halted smallProgram (smallState s) := by
  simp [Halted,smallProgram,smallState]

theorem small_values (s : MachineState) :
    (smallState s).indices 0=s.indices 0+1 ∧ (smallState s).indices 4400=s.indices 0 ∧
      (smallState s).indices 4401=1 ∧ (smallState s).indices 4402=s.indices 0-1 := by
  simp [smallState]

theorem small_frames (s : MachineState) :
    (smallState s).memory=s.memory ∧ (smallState s).registers=s.registers ∧
    (∀ i, i≠0 → i≠4400 → i≠4401 → i≠4402 → i≠4409 → (smallState s).indices i=s.indices i) := by
  refine ⟨rfl,rfl,?_⟩
  intro i h0 h4400 h4401 h4402 h4409
  simp [smallState,h0,h4400,h4401,h4402,h4409]

end NLAAnnulusTargetCountMachine
end
