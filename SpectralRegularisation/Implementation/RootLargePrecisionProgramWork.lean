module

/- One fixed245-entry source large-degree preparation: compute integer split
   choices from m, then derive and normalize the actual high derivative. -/
public import SpectralRegularisation.Implementation.RootLargeDerivativeProgramWork
public import SpectralRegularisation.Implementation.RootPrecisionProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootLargePrecisionProgram
open DeterministicSpectralRegularisation

def sourceCode : Program := NLARootLargeDerivativeProgram.preparationProgram
def precisionCode : Program := NLARootPrecisionProgram.precisionProgram
def firstCode : Program := sourceCode.map (relocateInstruction 0 (.copy 0 0 sourceCode.length))
def secondCode : Program := precisionCode.map
  (relocateInstruction sourceCode.length (.copy 0 0 (sourceCode.length+precisionCode.length)))
def preparationProgram : Program := firstCode++secondCode++[.halt]

theorem preparationProgram_length : preparationProgram.length=245 := by
  simp [preparationProgram,firstCode,secondCode,sourceCode,precisionCode,
    NLARootLargeDerivativeProgram.preparationProgram_length,NLARootPrecisionProgram.precisionProgram_size]

theorem first_embed : preparationProgram=embedProgram [] sourceCode (secondCode++[.halt])
    (.copy 0 0 sourceCode.length) := by
  simp [preparationProgram,embedProgram,firstCode,List.append_assoc]

theorem second_embed : preparationProgram=embedProgram firstCode precisionCode [.halt]
    (.copy 0 0 (sourceCode.length+precisionCode.length)) := by
  simp [preparationProgram,embedProgram,firstCode,secondCode,List.append_assoc]

theorem first_call (s result : MachineState) (hpc : s.pc=0) (ticks : ℕ)
    (he : execute sourceCode ticks s=some result) (hh : Halted sourceCode result) :
    execute preparationProgram (ticks+1) s=some {result with pc:=sourceCode.length} := by
  have hTrace := embedProgram_execute [] sourceCode (secondCode++[.halt])
    (.copy 0 0 sourceCode.length) ticks s result he
  rw [←first_embed] at hTrace
  have hRelocate (t : MachineState) : relocateState 0 t=t := by simp [relocateState]
  simp only [List.length_nil,hRelocate] at hTrace
  have hFetch := embedProgram_halt_target [] sourceCode (secondCode++[.halt])
    (.copy 0 0 sourceCode.length) result hh
  rw [←first_embed] at hFetch
  simp only [List.length_nil,hRelocate] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simp [execute,step,hFetch]

theorem second_call (s result : MachineState) (hpc : s.pc=sourceCode.length) (ticks : ℕ)
    (he : execute precisionCode ticks {s with pc:=0}=some result) (hh : Halted precisionCode result) :
    execute preparationProgram (ticks+1) s=some
      {result with pc:=sourceCode.length+precisionCode.length} := by
  let start : MachineState := {s with pc:=0}
  have hStart : relocateState firstCode.length start=s := by
    simp only [firstCode,List.length_map]
    change {s with pc:=sourceCode.length+0}=s
    rw [Nat.add_zero,←hpc]
  have hTrace := embedProgram_execute firstCode precisionCode [.halt]
    (.copy 0 0 (sourceCode.length+precisionCode.length)) ticks start result he
  rw [←second_embed,hStart] at hTrace
  have hFetch := embedProgram_halt_target firstCode precisionCode [.halt]
    (.copy 0 0 (sourceCode.length+precisionCode.length)) result hh
  rw [←second_embed] at hFetch
  change preparationProgram[firstCode.length+result.pc]?=
    some (.copy 0 0 (sourceCode.length+precisionCode.length)) at hFetch
  have hReturn : execute preparationProgram 1 (relocateState firstCode.length result)=
      some {result with pc:=sourceCode.length+precisionCode.length} := by
    simp [execute,step,hFetch,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem preparationProgram_halted (s : MachineState)
    (hpc : s.pc=sourceCode.length+precisionCode.length) : Halted preparationProgram s := by
  change preparationProgram[s.pc]?=some .halt
  rw [hpc]
  simpa only [preparationProgram,firstCode,secondCode,List.length_map,List.length_append] using
    (instruction_at_prefix (firstCode++secondCode) [] .halt)

end NLARootLargePrecisionProgram
end
