module

public import SpectralRegularisation.Implementation.RootFirstIndividualCallDataWork

@[expose] public section

/-! The actual five-instruction conditional header. It calls individual
sign directions exactly for flag1; return/batch/terminal paths reach their
own halt without pretending to execute a different direction producer. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualCall
open DeterministicSpectralRegularisation
attribute [local irreducible] callProgram

theorem header_length : headerProgram.length=5 := by decide

theorem program_stop_halted (s : MachineState) (hp : s.pc=stop) : Halted program s := by
  have hLen : (headerProgram++callProgram.map (relocateInstruction headerProgram.length .halt)).length=stop := by
    rw [List.length_append,List.length_map,header_length]
    rfl
  have h:=instruction_at_prefix (headerProgram++callProgram.map (relocateInstruction headerProgram.length .halt)) [] .halt
  rw [hLen] at h
  simpa only [Halted,program,embedProgram,List.append_assoc,hp] using h

theorem header_called (s : MachineState) (hc : s.indices 120190=1) :
    execute program 5 {s with pc:=0}=some (headerData s) := by
  simp [execute,step,program,embedProgram,headerProgram,headerData,hc]

theorem header_returned (s : MachineState) (hc : s.indices 120190=0) :
    execute program 4 {s with pc:=0}=some {headerData s with pc:=stop} := by
  simp [execute,step,program,embedProgram,headerProgram,headerData,hc]

theorem header_skipped (s : MachineState) (h0 : s.indices 120190≠0) (h1 : s.indices 120190≠1) :
    execute program 5 {s with pc:=0}=some {headerData s with pc:=stop} := by
  have hSmall : ¬s.indices 120190<1 := by omega
  have hTwo : ¬s.indices 120190<2 := by omega
  simp [execute,step,program,embedProgram,headerProgram,headerData,hSmall,hTwo]

end NLARootFirstIndividualCall
end

