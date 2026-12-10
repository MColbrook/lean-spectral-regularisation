module

public import SpectralRegularisation.Implementation.RootPhaseNatPowerWork
public import SpectralRegularisation.Implementation.NaturalIndexCodeWork

@[expose] public section

/-! Fixed ordinary m/k controller. Powers use the actual seven-instruction
natural kernel. Generic caller relocation/transfer proofs are attributed
ports of OrdinaryRectangularTransposeProgram, with zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLARootPhaseParametersProgram
open DeterministicSpectralRegularisation NLANaturalIndexCode

def initialAssignments : List Assignment := [
  .literal 107808 0,.literal 107807 1,.literal 107809 2,
  .add 107801 0 107808,.literal 107700 1,.literal 107710 1]

def phaseZeroAssignments : List Assignment := [.literal 107802 947,.literal 107803 1000]

def phaseOneAssignments : List Assignment := [.literal 107802 39,.literal 107803 50]

def targetMAssignments : List Assignment := [.add 107850 107801 107808,.add 107851 107802 107808]

def saveMAssignments : List Assignment := [
  .add 107804 107852 107808,.add 107806 107700 107807,
  .add 107850 107806 107808,.add 107851 107803 107808]

def advanceMAssignments : List Assignment := [
  .add 107700 107700 107807,.add 107806 107700 107807,
  .add 107850 107806 107808,.add 107851 107803 107808]

def targetKAssignments : List Assignment := [.add 107850 107801 107808,.literal 107851 25]

def saveKAssignments : List Assignment := [
  .add 107805 107852 107808,.add 107850 107710 107808,.literal 107851 144]

def advanceKAssignments : List Assignment := [
  .add 107710 107710 107807,.add 107850 107710 107808,.literal 107851 144]

def blockLengths : List ℕ := [
  (program initialAssignments).length,1,1,(program phaseZeroAssignments).length,
  (program phaseOneAssignments).length,(program targetMAssignments).length,
  NLARootPhaseNatPower.powerProgram.length,(program saveMAssignments).length,
  NLARootPhaseNatPower.powerProgram.length,1,(program advanceMAssignments).length,
  (program targetKAssignments).length,NLARootPhaseNatPower.powerProgram.length,
  (program saveKAssignments).length,NLARootPhaseNatPower.powerProgram.length,1,
  (program advanceKAssignments).length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (program initialAssignments)
  | 1 => [.indexBranchLT 107800 107807 (address 3) (address 2)]
  | 2 => [.indexBranchLT 107800 107809 (address 4) (address 11)]
  | 3 => call 3 5 (program phaseZeroAssignments)
  | 4 => call 4 5 (program phaseOneAssignments)
  | 5 => call 5 6 (program targetMAssignments)
  | 6 => call 6 7 NLARootPhaseNatPower.powerProgram
  | 7 => call 7 8 (program saveMAssignments)
  | 8 => call 8 9 NLARootPhaseNatPower.powerProgram
  | 9 => [.indexBranchLT 107804 107852 (address 11) (address 10)]
  | 10 => call 10 8 (program advanceMAssignments)
  | 11 => call 11 12 (program targetKAssignments)
  | 12 => call 12 13 NLARootPhaseNatPower.powerProgram
  | 13 => call 13 14 (program saveKAssignments)
  | 14 => call 14 15 NLARootPhaseNatPower.powerProgram
  | 15 => [.indexBranchLT 107852 107805 (address 16) (address 17)]
  | 16 => call 16 14 (program advanceKAssignments)
  | _ => [.halt]

def phaseProgram : Program := (List.range 18).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 18).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 18).drop (b+1)).flatMap block

def callResult (_b next : ℕ) (state : MachineState) : MachineState := {state with pc:=address next}

def prepared (b next : ℕ) (args : List Assignment) (state : MachineState) : MachineState :=
  callResult b next (run args {state with pc:=0})

def guardResult (left right yes no : ℕ) (state : MachineState) : MachineState :=
  {state with pc:=if state.indices left < state.indices right then address yes else address no}

theorem block_length (b : ℕ) (hb : b<18) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem root_split (b : ℕ) (hb : b<18) :
    phaseProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [phaseProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem beforeBlocks_length (b : ℕ) (hb : b<18) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<18)
    (hBlock : block b=call b next kernel) :
    phaseProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<18)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute phaseProgram (ticks+1) initial=some (callResult b next result) := by
  let source : MachineState := {initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length source=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hpc]
  have hTrace:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks source result he
  rw [←root_at_call b next kernel hb hBlock,hStart] at hTrace
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←root_at_call b next kernel hb hBlock] at hFetch
  change phaseProgram[(beforeBlocks b).length+result.pc]?=some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute phaseProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult b next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem guard_execute (b left right yes no : ℕ) (hb : b<18)
    (hBlock : block b=[.indexBranchLT left right (address yes) (address no)])
    (state : MachineState) (hp : state.pc=address b) :
    execute phaseProgram 1 state=some (guardResult left right yes no state) := by
  have hFetch : phaseProgram[address b]?=some (.indexBranchLT left right (address yes) (address no)) := by
    rw [root_split b hb,←beforeBlocks_length b hb,hBlock]
    simpa only [List.append_assoc,List.singleton_append] using
      instruction_at_prefix (beforeBlocks b) (afterBlocks b) (.indexBranchLT left right (address yes) (address no))
  simp [execute,step,hp,hFetch,guardResult]

theorem root_halted (state : MachineState) (hp : state.pc=address 17) : Halted phaseProgram state := by
  change phaseProgram[state.pc]?=some .halt
  rw [hp,root_split 17 (by decide),←beforeBlocks_length 17 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 17) (afterBlocks 17) .halt

end NLARootPhaseParametersProgram
end
