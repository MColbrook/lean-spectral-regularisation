module

public import SpectralRegularisation.Implementation.ComplexSelectionCallerWork
public import SpectralRegularisation.Implementation.ComplexShiftExecutionWork

@[expose] public section

/-! One fixed ordinary-copy, complex-pair sort, and additive-jitter program.
ABI96000=count,96001=original nodes,96002=sorted buffer,96003=shifted buffer.
The original low dimension and pointer registers0,15,16 are saved and restored. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexSortShiftProgram
open DeterministicSpectralRegularisation

def setup : Program := [
  .indexLiteral 96990 0 1,.indexLiteral 96991 2 2,
  .indexAdd 96900 0 96990 3,.indexAdd 96901 15 96990 4,
  .indexAdd 96902 16 96990 5,.indexMul 0 96000 96991 6,
  .indexAdd 15 96001 96990 7,.indexAdd 16 96002 96990 8]

def copyCode : Program := copyWordsProgram.map
  (relocateInstruction 8 (.indexAdd 0 96900 96990 20))

def restoreCode : Program := [
  .indexAdd 15 96901 96990 21,.indexAdd 16 96902 96990 22]

def sortPrefix : Program := setup++copyCode++restoreCode

def sortCode : Program := NLAComplexSelectionProgram.sortProgram.map
  (relocateInstruction 22 (.copy 0 0 54))

def shiftPrefix : Program := sortPrefix++sortCode

def shiftCode : Program := NLAComplexShiftProgram.shiftProgram.map
  (relocateInstruction 54 .halt)

def fullProgram : Program := shiftPrefix++shiftCode

def setupState (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 96990 0
  let ix:=Function.update ix 96991 2
  let ix:=Function.update ix 96900 (s.indices 0)
  let ix:=Function.update ix 96901 (s.indices 15)
  let ix:=Function.update ix 96902 (s.indices 16)
  let ix:=Function.update ix 0 (s.indices 96000*2)
  let ix:=Function.update ix 15 (s.indices 96001)
  let ix:=Function.update ix 16 (s.indices 96002)
  {s with
    pc:=8
    indices:=ix}

def restored (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 0 (s.indices 96900+s.indices 96990)
  let ix:=Function.update ix 15 (s.indices 96901+s.indices 96990)
  let ix:=Function.update ix 16 (s.indices 96902+s.indices 96990)
  {s with
    pc:=22
    indices:=ix}

theorem setup_length : setup.length=8 := rfl

theorem sortPrefix_length : sortPrefix.length=22 := rfl

theorem shiftPrefix_length : shiftPrefix.length=54 := rfl

theorem fullProgram_length : fullProgram.length=74 := rfl

theorem as_copy : fullProgram=embedProgram setup copyWordsProgram
    (restoreCode++sortCode++shiftCode) (.indexAdd 0 96900 96990 20) := by
  simp [fullProgram,shiftPrefix,sortPrefix,copyCode,embedProgram,setup_length,List.append_assoc]

theorem as_sort : fullProgram=embedProgram sortPrefix NLAComplexSelectionProgram.sortProgram
    shiftCode (.copy 0 0 54) := by
  simp [fullProgram,shiftPrefix,sortCode,embedProgram,sortPrefix_length,List.append_assoc]

theorem as_shift : fullProgram=embedProgram shiftPrefix NLAComplexShiftProgram.shiftProgram
    [] .halt := by
  simp [fullProgram,shiftCode,embedProgram,shiftPrefix_length]

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute fullProgram 8 s=some (setupState s) := by
  simp [execute,step,fullProgram,shiftPrefix,sortPrefix,setup,setupState,hp]

theorem restore_execute (s : MachineState) (hp : s.pc=19) :
    execute fullProgram 3 s=some (restored s) := by
  simp [execute,step,fullProgram,shiftPrefix,sortPrefix,setup,copyCode,copyWordsProgram,
    restoreCode,relocateInstruction,restored,hp]

theorem sort_return_execute (s : MachineState) (hp : s.pc=53) :
    execute fullProgram 1 s=some {s with pc:=54} := by
  simp [execute,step,fullProgram,shiftPrefix,sortPrefix,setup,copyCode,copyWordsProgram,
    restoreCode,sortCode,NLAComplexSelectionProgram.sortProgram,relocateInstruction,hp]

theorem full_halted (s : MachineState) (hp : s.pc=73) : Halted fullProgram s := by
  simp [Halted,fullProgram,shiftPrefix,sortPrefix,setup,copyCode,copyWordsProgram,
    restoreCode,sortCode,NLAComplexSelectionProgram.sortProgram,shiftCode,
    NLAComplexShiftProgram.shiftProgram,relocateInstruction,hp]

theorem keeps_step : NLARealRegisterFrames.programKeepsReal fullProgram 190 := by
  unfold NLARealRegisterFrames.programKeepsReal
  decide

theorem real_writes : NLARealRegisterFrames.programRealWritesBelow fullProgram 195 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

theorem index_writes : programIndexWritesBelow fullProgram 98000 := by
  unfold programIndexWritesBelow
  decide

theorem index_write_regions : fullProgram.all (fun inst =>
    match inst.indexDestination with
    | none => true
    | some d => decide (d < 7 ∨ d=15 ∨ d=16 ∨ 96900 ≤ d))=true := by
  decide

theorem keeps_protected_index (i : ℕ) (hi : 7 ≤ i) (hb : i < 96900)
    (h15 : i≠15) (h16 : i≠16) : programKeepsIndex fullProgram i := by
  apply List.all_eq_true.mpr
  intro inst hmem
  have hg:=(List.all_eq_true.mp index_write_regions) inst hmem
  apply decide_eq_true
  cases hd : inst.indexDestination with
  | none => simp [hd]
  | some d =>
    have hr : d < 7 ∨ d=15 ∨ d=16 ∨ 96900 ≤ d := by
      simpa only [hd,decide_eq_true_eq] using hg
    simp only [hd,ne_eq,Option.some.injEq]
    omega

end NLAComplexSortShiftProgram
end
