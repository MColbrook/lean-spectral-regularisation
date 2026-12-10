module

/- One fixed184-entry source large-degree preparation: compute integer split
   choices from m, then derive and normalize the actual high derivative. -/
public import SpectralRegularisation.Implementation.RootSplitParameterProgramWork
public import SpectralRegularisation.Implementation.HighDerivativeProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootLargeDerivativeProgram
open DeterministicSpectralRegularisation

def parameterCode : Program := NLARootSplitParameterProgram.parameterProgram
def derivativeCode : Program := NLAHighDerivativeProgram.derivativeProgram
def firstCode : Program := parameterCode.map (relocateInstruction 0 (.copy 0 0 parameterCode.length))
def secondCode : Program := derivativeCode.map
  (relocateInstruction parameterCode.length (.copy 0 0 (parameterCode.length+derivativeCode.length)))
def preparationProgram : Program := firstCode++secondCode++[.halt]

theorem preparationProgram_length : preparationProgram.length=184 := by
  simp [preparationProgram,firstCode,secondCode,parameterCode,derivativeCode,
    NLARootSplitParameterProgram.parameterProgram_size,NLAHighDerivativeProgram.derivativeProgram_size]

theorem first_embed : preparationProgram=embedProgram [] parameterCode (secondCode++[.halt])
    (.copy 0 0 parameterCode.length) := by
  simp [preparationProgram,embedProgram,firstCode,List.append_assoc]

theorem second_embed : preparationProgram=embedProgram firstCode derivativeCode [.halt]
    (.copy 0 0 (parameterCode.length+derivativeCode.length)) := by
  simp [preparationProgram,embedProgram,firstCode,secondCode,List.append_assoc]

theorem first_call (s result : MachineState) (hpc : s.pc=0) (ticks : ℕ)
    (he : execute parameterCode ticks s=some result) (hh : Halted parameterCode result) :
    execute preparationProgram (ticks+1) s=some {result with pc:=parameterCode.length} := by
  have hTrace := embedProgram_execute [] parameterCode (secondCode++[.halt])
    (.copy 0 0 parameterCode.length) ticks s result he
  rw [←first_embed] at hTrace
  have hRelocate (t : MachineState) : relocateState 0 t=t := by simp [relocateState]
  simp only [List.length_nil,hRelocate] at hTrace
  have hFetch := embedProgram_halt_target [] parameterCode (secondCode++[.halt])
    (.copy 0 0 parameterCode.length) result hh
  rw [←first_embed] at hFetch
  simp only [List.length_nil,hRelocate] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simp [execute,step,hFetch]

theorem second_call (s result : MachineState) (hpc : s.pc=parameterCode.length) (ticks : ℕ)
    (he : execute derivativeCode ticks {s with pc:=0}=some result) (hh : Halted derivativeCode result) :
    execute preparationProgram (ticks+1) s=some
      {result with pc:=parameterCode.length+derivativeCode.length} := by
  let start : MachineState := {s with pc:=0}
  have hStart : relocateState firstCode.length start=s := by
    simp only [firstCode,List.length_map]
    change {s with pc:=parameterCode.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute firstCode derivativeCode [.halt]
    (.copy 0 0 (parameterCode.length+derivativeCode.length)) ticks start result he
  rw [←second_embed,hStart] at hTrace
  have hFetch := embedProgram_halt_target firstCode derivativeCode [.halt]
    (.copy 0 0 (parameterCode.length+derivativeCode.length)) result hh
  rw [←second_embed] at hFetch
  change preparationProgram[firstCode.length+result.pc]?=
    some (.copy 0 0 (parameterCode.length+derivativeCode.length)) at hFetch
  have hReturn : execute preparationProgram 1 (relocateState firstCode.length result)=
      some {result with pc:=parameterCode.length+derivativeCode.length} := by
    simp [execute,step,hFetch,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem preparationProgram_halted (s : MachineState)
    (hpc : s.pc=parameterCode.length+derivativeCode.length) : Halted preparationProgram s := by
  change preparationProgram[s.pc]?=some .halt
  rw [hpc]
  simpa only [preparationProgram,firstCode,secondCode,List.length_map,List.length_append] using
    (instruction_at_prefix (firstCode++secondCode) [] .halt)

end NLARootLargeDerivativeProgram
end
