module

public import SpectralRegularisation.Implementation.ComplexProjectionRootWork
public import SpectralRegularisation.Implementation.HalfIndexMachineWork
public import SpectralRegularisation.Implementation.RealMergeSortRootWork

@[expose] public section

/-! One fixed program for coordinate medians of a nonempty ordinary complex
array. Input count0, source15 and a fresh four-real-array arena16 are ordinary
indices. The two computed median coordinates are returned in real8/9.
The input count/source/arena are restored. Sorting and halving are executed
subprograms; no sorted array, middle index, trace or clock is supplied. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLAComplexMedianProgram
open DeterministicSpectralRegularisation

def medianPrefix : Program := [
  .indexLiteral 5109 0 1,.indexLiteral 5110 1 2,
  .indexAdd 5100 0 5109 3,.indexAdd 5101 15 5109 4,.indexAdd 5102 16 5109 5,
  .indexAdd 5104 16 0 6,.indexAdd 5103 5104 0 7,.indexAdd 5105 5103 0 8,
  .indexAdd 17 5103 5109 9]

def realSortSetupTail : Program := [
  .indexAdd 0 5100 5109 35,.indexAdd 15 5102 5109 36,.indexAdd 16 5104 5109 37]

def imagSortSetupTail : Program := [
  .indexAdd 0 5100 5109 91,.indexAdd 15 5103 5109 92,.indexAdd 16 5105 5109 93]

def medianFinishTail : Program := [
  .read 8 2 147,.indexAdd 2 5002 5106 148,.read 9 2 149,
  .indexAdd 0 5100 5109 150,.indexAdd 15 5101 5109 151,
  .indexAdd 16 5102 5109 152,.halt]

def medianProgram : Program := medianPrefix ++
  NLAComplexProjectionMachine.projectProgram.map (relocateInstruction 9 (.indexAdd 0 5100 5109 25)) ++
  NLAHalfIndexMachine.halfProgram.map (relocateInstruction 25 (.indexAdd 5106 1 5109 34)) ++
  realSortSetupTail ++
  NLARealMergeSortProgram.sortProgram.map (relocateInstruction 37 (.indexAdd 5107 5002 5109 90)) ++
  imagSortSetupTail ++
  NLARealMergeSortProgram.sortProgram.map (relocateInstruction 93 (.indexAdd 2 5107 5106 146)) ++
  medianFinishTail

def initialized (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 5109 0
  let f:=Function.update f 5110 1
  let f:=Function.update f 5100 (s.indices 0)
  let f:=Function.update f 5101 (s.indices 15)
  let f:=Function.update f 5102 (s.indices 16)
  let f:=Function.update f 5104 (s.indices 16+s.indices 0)
  let f:=Function.update f 5103 (s.indices 16+s.indices 0+s.indices 0)
  let f:=Function.update f 5105 (s.indices 16+s.indices 0+s.indices 0+s.indices 0)
  {s with pc:=9,indices:=Function.update f 17 (s.indices 16+s.indices 0+s.indices 0)}

def beforeHalf (s : MachineState) : MachineState :=
  {s with pc:=25,indices:=Function.update s.indices 0 (s.indices 5100+s.indices 5109)}

def beforeRealSort (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 5106 (s.indices 1+s.indices 5109)
  let f:=Function.update f 0 (s.indices 5100+s.indices 5109)
  let f:=Function.update f 15 (s.indices 5102+s.indices 5109)
  {s with pc:=37,indices:=Function.update f 16 (s.indices 5104+s.indices 5109)}

def beforeImagSort (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 5107 (s.indices 5002+s.indices 5109)
  let f:=Function.update f 0 (s.indices 5100+s.indices 5109)
  let f:=Function.update f 15 (s.indices 5103+s.indices 5109)
  {s with pc:=93,indices:=Function.update f 16 (s.indices 5105+s.indices 5109)}

def finished (s : MachineState) : MachineState :=
  let f:=Function.update s.indices 2 (s.indices 5002+s.indices 5106)
  let f:=Function.update f 0 (s.indices 5100+s.indices 5109)
  let f:=Function.update f 15 (s.indices 5101+s.indices 5109)
  let f:=Function.update f 16 (s.indices 5102+s.indices 5109)
  let g:=Function.update s.registers 8 (s.memory (s.indices 5107+s.indices 5106))
  {s with pc:=152,indices:=f,registers:=Function.update g 9 (s.memory (s.indices 5002+s.indices 5106))}

theorem medianProgram_length : medianProgram.length=153 := rfl

theorem prefix_length : medianPrefix.length=9 := rfl

theorem project_embedding : medianProgram=embedProgram (medianProgram.take 9)
    NLAComplexProjectionMachine.projectProgram (medianProgram.drop 25) (.indexAdd 0 5100 5109 25) := by
  decide

theorem half_embedding : medianProgram=embedProgram (medianProgram.take 25)
    NLAHalfIndexMachine.halfProgram (medianProgram.drop 34) (.indexAdd 5106 1 5109 34) := by
  decide

theorem real_sort_embedding : medianProgram=embedProgram (medianProgram.take 37)
    NLARealMergeSortProgram.sortProgram (medianProgram.drop 90) (.indexAdd 5107 5002 5109 90) := by
  decide

theorem imag_sort_embedding : medianProgram=embedProgram (medianProgram.take 93)
    NLARealMergeSortProgram.sortProgram (medianProgram.drop 146) (.indexAdd 2 5107 5106 146) := by
  decide

theorem initialize_execute (s : MachineState) (hpc : s.pc=0) :
    execute medianProgram 9 s=some (initialized s) := by
  simp [execute,step,medianProgram,medianPrefix,initialized,hpc]

theorem beforeHalf_execute (s : MachineState) (hpc : s.pc=24) :
    execute medianProgram 1 s=some (beforeHalf s) := by
  simp [execute,step,medianProgram,medianPrefix,realSortSetupTail,imagSortSetupTail,
    NLAComplexProjectionMachine.projectProgram,relocateInstruction,beforeHalf,hpc]

theorem beforeRealSort_execute (s : MachineState) (hpc : s.pc=33) :
    execute medianProgram 4 s=some (beforeRealSort s) := by
  simp [execute,step,medianProgram,medianPrefix,realSortSetupTail,imagSortSetupTail,
    NLAComplexProjectionMachine.projectProgram,NLAHalfIndexMachine.halfProgram,
    relocateInstruction,beforeRealSort,hpc]

theorem beforeImagSort_execute (s : MachineState) (hpc : s.pc=89) :
    execute medianProgram 4 s=some (beforeImagSort s) := by
  have h89 : medianProgram[89]?=some (.indexAdd 5107 5002 5109 90) := rfl
  have h90 : medianProgram[90]?=some (.indexAdd 0 5100 5109 91) := rfl
  have h91 : medianProgram[91]?=some (.indexAdd 15 5103 5109 92) := rfl
  have h92 : medianProgram[92]?=some (.indexAdd 16 5105 5109 93) := rfl
  simp [execute,step,hpc,h89,h90,h91,h92,beforeImagSort]

theorem finished_execute (s : MachineState) (hpc : s.pc=145) :
    execute medianProgram 7 s=some (finished s) := by
  have h145 : medianProgram[145]?=some (.indexAdd 2 5107 5106 146) := rfl
  have h146 : medianProgram[146]?=some (.read 8 2 147) := rfl
  have h147 : medianProgram[147]?=some (.indexAdd 2 5002 5106 148) := rfl
  have h148 : medianProgram[148]?=some (.read 9 2 149) := rfl
  have h149 : medianProgram[149]?=some (.indexAdd 0 5100 5109 150) := rfl
  have h150 : medianProgram[150]?=some (.indexAdd 15 5101 5109 151) := rfl
  have h151 : medianProgram[151]?=some (.indexAdd 16 5102 5109 152) := rfl
  simp [execute,step,hpc,h145,h146,h147,h148,h149,h150,h151,finished]

theorem median_halted (s : MachineState) (hpc : s.pc=152) : Halted medianProgram s := by
  have h152 : medianProgram[152]?=some .halt := rfl
  simp [Halted,hpc,h152]

theorem median_index_writes : programIndexWritesBelow medianProgram 5111 := by
  unfold programIndexWritesBelow
  decide

theorem median_real_writes : NLARealRegisterFrames.programRealWritesBelow medianProgram 10 := by
  unfold NLARealRegisterFrames.programRealWritesBelow
  decide

end NLAComplexMedianProgram
end
