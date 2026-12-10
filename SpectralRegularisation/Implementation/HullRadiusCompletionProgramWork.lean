module

/- One fixed program completes both arrays from the ordinary stored hull:
   first the exact zero-prefix writer, then every positive hull edge. -/
public import SpectralRegularisation.Implementation.ZeroHullPrefixCallerWork
public import SpectralRegularisation.Implementation.HullRadiusArrayCostWork

@[expose] public section

noncomputable section
namespace NLAHullRadiusCompletionProgram
open DeterministicSpectralRegularisation NLAZeroHullPrefixControl

def beforeArray : Program := prefixProgram.map (relocateInstruction 0 (.copy 0 0 79))
def completionProgram : Program :=
  embedProgram beforeArray NLAHullRadiusArrayControl.arrayProgram [] .halt

theorem beforeArray_length : beforeArray.length = 79 := by
  simp only [beforeArray,List.length_map,prefixProgram_length]

theorem completionProgram_length : completionProgram.length = 343 := by
  simp only [completionProgram,embedProgram,List.length_append,List.length_map,List.length_nil,
    Nat.add_zero,beforeArray_length,NLAHullRadiusArrayControl.arrayProgram_length]

theorem completion_as_zero : completionProgram =
    embedProgram [] prefixProgram
      (NLAHullRadiusArrayControl.arrayProgram.map (relocateInstruction 79 .halt)) (.copy 0 0 79) := by
  simp only [completionProgram,embedProgram,beforeArray_length,beforeArray,List.length_nil,
    Nat.zero_add,List.nil_append,List.append_nil,List.length_map,prefixProgram_length]

theorem completion_as_array : completionProgram =
    embedProgram beforeArray NLAHullRadiusArrayControl.arrayProgram [] .halt := rfl

def arrayReady (s : MachineState) : MachineState := {s with pc := 79}

theorem return_execute (s : MachineState)
    (hFetch : completionProgram[s.pc]? = some (.copy 0 0 79)) :
    execute completionProgram 1 s = some (arrayReady s) := by
  simp [execute,step,hFetch,arrayReady]

end NLAHullRadiusCompletionProgram
end
