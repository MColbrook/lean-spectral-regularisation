module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorGreedyCodeWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightPostWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorWeightControlWork

@[expose] public section

/-! Fixed graph for all exact weights and priority decision. Generic graph
proofs are attributed ports of the checked point/front graph, with zero
repeated proof credit. Every call-return transfer is charged. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorWeightProgram
open DeterministicSpectralRegularisation

def blockLengths : List ℕ := [NLAIndividualReferenceSelectorWeightControl.headerProgram.length,
  1,NLAIndividualReferenceSelectorGreedyCode.greedyProgram.length,
  NLAIndividualReferenceSelectorWeightPost.postProgram.length,
  NLAIndividualReferenceSelectorWeightControl.decisionProgram.length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 NLAIndividualReferenceSelectorWeightControl.headerProgram
  | 1 => [.indexBranchLT 114200 0 (address 2) (address 4)]
  | 2 => call 2 3 NLAIndividualReferenceSelectorGreedyCode.greedyProgram
  | 3 => call 3 1 NLAIndividualReferenceSelectorWeightPost.postProgram
  | 4 => call 4 5 NLAIndividualReferenceSelectorWeightControl.decisionProgram
  | _ => [.halt]

def weightProgram : Program := (List.range 6).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 6).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 6).drop (b+1)).flatMap block

def callResult (next : ℕ) (s : MachineState) : MachineState := {s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<6) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem beforeBlocks_length (b : ℕ) (hb : b<6) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_split (b : ℕ) (hb : b<6) :
    weightProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [weightProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block b=call b next kernel) :
    weightProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<6)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute weightProgram (ticks+1) initial=some (callResult next result) := by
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
  change weightProgram[(beforeBlocks b).length+result.pc]?=some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute weightProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem root_at_instruction (b : ℕ) (instruction : Instruction) (hb : b<6)
    (hBlock : block b=[instruction]) : weightProgram[address b]?=some instruction := by
  rw [root_split b hb,←beforeBlocks_length b hb,hBlock]
  simpa only [List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks b) (afterBlocks b) instruction

theorem guard_execute (s : MachineState) (hp : s.pc=address 1) :
    execute weightProgram 1 s=some {s with pc:=if s.indices 114200<s.indices 0 then address 2 else address 4} := by
  have hFetch:=root_at_instruction 1 (.indexBranchLT 114200 0 (address 2) (address 4)) (by decide) rfl
  simp [execute,step,hp,hFetch]

theorem program_halted (s : MachineState) (hp : s.pc=address 5) : Halted weightProgram s := by
  change weightProgram[s.pc]?=some .halt
  rw [hp]
  exact root_at_instruction 5 .halt (by decide) rfl

theorem address_zero : address 0=0 := rfl

end NLAIndividualReferenceSelectorWeightProgram
end
