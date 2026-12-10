module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorDistanceWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointSetupWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointTailWork

@[expose] public section

/-! One actual point scans all n nodes, skips only its own index, then
writes its gap and score. Relocation/call arguments are attributed ports
of the checked ordinary-loop graph, with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorPointProgram
open DeterministicSpectralRegularisation

def seedProgram : Program := [.copy 8 9 1,.indexLiteral 114110 0 2,.halt]

def minProgram : Program := [.branchLT 9 8 1 2,.copy 8 9 2,.halt]

def advanceProgram : Program := [.indexAdd 114110 114110 114131 1,.halt]

def blockLengths : List ℕ := [NLAIndividualReferenceSelectorPointSetup.setupProgram.length,
  NLAIndividualReferenceSelectorDistance.distanceProgram.length,seedProgram.length,
  1,1,1,NLAIndividualReferenceSelectorDistance.distanceProgram.length,
  minProgram.length,advanceProgram.length,NLAIndividualReferenceSelectorPointTail.tailProgram.length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 NLAIndividualReferenceSelectorPointSetup.setupProgram
  | 1 => call 1 2 NLAIndividualReferenceSelectorDistance.distanceProgram
  | 2 => call 2 3 seedProgram
  | 3 => [.indexBranchLT 114110 114100 (address 4) (address 9)]
  | 4 => [.indexBranchLT 114110 114106 (address 6) (address 5)]
  | 5 => [.indexBranchLT 114106 114110 (address 6) (address 8)]
  | 6 => call 6 7 NLAIndividualReferenceSelectorDistance.distanceProgram
  | 7 => call 7 8 minProgram
  | 8 => call 8 3 advanceProgram
  | 9 => call 9 10 NLAIndividualReferenceSelectorPointTail.tailProgram
  | _ => [.halt]

def pointProgram : Program := (List.range 11).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 11).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 11).drop (b+1)).flatMap block

def callResult (next : ℕ) (s : MachineState) : MachineState := {s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<11) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem beforeBlocks_length (b : ℕ) (hb : b<11) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_split (b : ℕ) (hb : b<11) :
    pointProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [pointProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block b=call b next kernel) :
    pointProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<11)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute pointProgram (ticks+1) initial=some (callResult next result) := by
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
  change pointProgram[(beforeBlocks b).length+result.pc]?=some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute pointProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem root_at_instruction (b : ℕ) (instruction : Instruction) (hb : b<11)
    (hBlock : block b=[instruction]) : pointProgram[address b]?=some instruction := by
  rw [root_split b hb,←beforeBlocks_length b hb,hBlock]
  simpa only [List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks b) (afterBlocks b) instruction

theorem guard_execute (s : MachineState) (hp : s.pc=address 3) :
    execute pointProgram 1 s=some {s with pc:=if s.indices 114110<s.indices 114100 then address 4 else address 9} := by
  have hFetch:=root_at_instruction 3 (.indexBranchLT 114110 114100 (address 4) (address 9)) (by decide) rfl
  simp [execute,step,hp,hFetch]

theorem lower_execute (s : MachineState) (hp : s.pc=address 4) :
    execute pointProgram 1 s=some {s with pc:=if s.indices 114110<s.indices 114106 then address 6 else address 5} := by
  have hFetch:=root_at_instruction 4 (.indexBranchLT 114110 114106 (address 6) (address 5)) (by decide) rfl
  simp [execute,step,hp,hFetch]

theorem upper_execute (s : MachineState) (hp : s.pc=address 5) :
    execute pointProgram 1 s=some {s with pc:=if s.indices 114106<s.indices 114110 then address 6 else address 8} := by
  have hFetch:=root_at_instruction 5 (.indexBranchLT 114106 114110 (address 6) (address 8)) (by decide) rfl
  simp [execute,step,hp,hFetch]

theorem program_halted (s : MachineState) (hp : s.pc=address 10) : Halted pointProgram s := by
  change pointProgram[s.pc]?=some .halt
  rw [hp]
  exact root_at_instruction 10 .halt (by decide) rfl

theorem address_zero : address 0=0 := rfl

end NLAIndividualReferenceSelectorPointProgram
end
