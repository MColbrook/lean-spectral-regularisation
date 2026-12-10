module

public import SpectralRegularisation.Implementation.NaturalIndexCodeWork
public import SpectralRegularisation.Implementation.ComplexSortShiftEndpointWork

@[expose] public section

/-! Actual frontier allocation for the complete complex sort and shift.
Input Nat0=n,Nat31=frontier,Nat91051=original nodes,REAL190=step.
Both new buffers are allocated by executed index arithmetic. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShiftAllocatedProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def setupAssignments : List Assignment := [
  .literal 96800 0,.literal 96801 2,.add 96000 0 96800,
  .add 96001 91051 96800,.add 96002 31 96800,.mul 96802 0 96801,
  .add 96003 31 96802,.add 96803 96003 96802]

def before : Program := code setupAssignments 0

def after : Program := [.indexAdd 31 96803 96800 83,.halt]

def allocatedProgram : Program :=
  embedProgram before NLAComplexSortShiftProgram.fullProgram after
    (.indexAdd 91051 96003 96800 82)

def returned (s : MachineState) : MachineState :=
  {s with
    pc:=83
    indices:=Function.update
      (Function.update s.indices 91051 (s.indices 96003+s.indices 96800))
      31 (s.indices 96803+s.indices 96800)}

theorem before_length : before.length=8 := rfl

theorem allocatedProgram_length : allocatedProgram.length=84 := rfl

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute allocatedProgram 8 s=some (run setupAssignments s) := by
  have he:=code_execute setupAssignments []
    (NLAComplexSortShiftProgram.fullProgram.map
      (relocateInstruction 8 (.indexAdd 91051 96003 96800 82))++after) s hp
  have hlength : setupAssignments.length=8 := rfl
  rw [hlength] at he
  unfold allocatedProgram embedProgram
  rw [before_length]
  simpa only [before,List.length_nil,List.nil_append,List.append_assoc] using he

theorem setup_values (s : MachineState) :
    (run setupAssignments s).indices 0=s.indices 0 ∧
    (run setupAssignments s).indices 31=s.indices 31 ∧
    (run setupAssignments s).indices 96000=s.indices 0 ∧
    (run setupAssignments s).indices 96001=s.indices 91051 ∧
    (run setupAssignments s).indices 96002=s.indices 31 ∧
    (run setupAssignments s).indices 96003=s.indices 31+2*s.indices 0 ∧
    (run setupAssignments s).indices 96800=0 ∧
    (run setupAssignments s).indices 96803=s.indices 31+4*s.indices 0 := by
  simp [setupAssignments,run,applyAssignment,destination,value,Nat.mul_comm] <;> omega

theorem setup_index_frame (s : MachineState) (i : ℕ)
    (hi : i ∉ [96000,96001,96002,96003,96800,96801,96802,96803]) :
    (run setupAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hi
  simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [destination] <;> tauto

theorem returned_execute (s : MachineState) (hp : s.pc=81) :
    execute allocatedProgram 2 s=some (returned s) := by
  simp [execute,step,allocatedProgram,embedProgram,before,setupAssignments,code,instruction,
    NLAComplexSortShiftProgram.fullProgram,NLAComplexSortShiftProgram.shiftPrefix,
    NLAComplexSortShiftProgram.sortPrefix,NLAComplexSortShiftProgram.setup,
    NLAComplexSortShiftProgram.copyCode,copyWordsProgram,NLAComplexSortShiftProgram.restoreCode,
    NLAComplexSortShiftProgram.sortCode,NLAComplexSelectionProgram.sortProgram,
    NLAComplexSortShiftProgram.shiftCode,NLAComplexShiftProgram.shiftProgram,
    relocateInstruction,after,returned,hp]

theorem returned_halted (s : MachineState) : Halted allocatedProgram (returned s) := by
  simp [Halted,allocatedProgram,embedProgram,before,setupAssignments,code,instruction,
    NLAComplexSortShiftProgram.fullProgram,NLAComplexSortShiftProgram.shiftPrefix,
    NLAComplexSortShiftProgram.sortPrefix,NLAComplexSortShiftProgram.setup,
    NLAComplexSortShiftProgram.copyCode,copyWordsProgram,NLAComplexSortShiftProgram.restoreCode,
    NLAComplexSortShiftProgram.sortCode,NLAComplexSelectionProgram.sortProgram,
    NLAComplexSortShiftProgram.shiftCode,NLAComplexShiftProgram.shiftProgram,
    relocateInstruction,after,returned]

end NLAComplexSortShiftAllocatedProgram
end
