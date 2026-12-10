module

public import SpectralRegularisation.Implementation.IndividualReferenceSelectorPointRootWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontHeaderWork
public import SpectralRegularisation.Implementation.IndividualReferenceSelectorFrontPostWork

@[expose] public section

/-! Actual all-point gap/score scan. Fixed setup, guarded point calls, physical
score reads/count/max updates and final frontier publication. Generic graph
proofs are attributed ports with zero repeated proof credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAIndividualReferenceSelectorFrontProgram
open DeterministicSpectralRegularisation

def finishProgram : Program := [.indexAdd 31 114108 114109 1,.halt]

def blockLengths : List ℕ := [(NLANaturalIndexCode.program
  NLAIndividualReferenceSelectorFrontHeader.headerAssignments).length,
  NLAIndividualReferenceSelectorFrontHeader.scalarProgram.length,1,
  NLAIndividualReferenceSelectorPointProgram.pointProgram.length,
  NLAIndividualReferenceSelectorFrontPost.postProgram.length,finishProgram.length,1]

def address (b : ℕ) : ℕ := (blockLengths.take b).sum

def call (b next : ℕ) (kernel : Program) : Program :=
  kernel.map (relocateInstruction (address b) (.copy 0 0 (address next)))

def block : ℕ → Program
  | 0 => call 0 1 (NLANaturalIndexCode.program NLAIndividualReferenceSelectorFrontHeader.headerAssignments)
  | 1 => call 1 2 NLAIndividualReferenceSelectorFrontHeader.scalarProgram
  | 2 => [.indexBranchLT 114106 114100 (address 3) (address 5)]
  | 3 => call 3 4 NLAIndividualReferenceSelectorPointProgram.pointProgram
  | 4 => call 4 2 NLAIndividualReferenceSelectorFrontPost.postProgram
  | 5 => call 5 6 finishProgram
  | _ => [.halt]

def frontProgram : Program := (List.range 7).flatMap block

def beforeBlocks (b : ℕ) : Program := ((List.range 7).take b).flatMap block

def afterBlocks (b : ℕ) : Program := ((List.range 7).drop (b+1)).flatMap block

def callResult (next : ℕ) (s : MachineState) : MachineState := {s with pc:=address next}

theorem block_length (b : ℕ) (hb : b<7) : (block b).length=blockLengths.getD b 0 := by
  interval_cases b <;> simp [block,call,blockLengths]

theorem beforeBlocks_length (b : ℕ) (hb : b<7) : (beforeBlocks b).length=address b := by
  interval_cases b <;> simp [beforeBlocks,address,List.range_succ,block_length,blockLengths]

theorem root_split (b : ℕ) (hb : b<7) :
    frontProgram=beforeBlocks b++block b++afterBlocks b := by
  interval_cases b <;> simp [frontProgram,beforeBlocks,afterBlocks,List.range_succ,List.append_assoc]

theorem root_at_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) :
    frontProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b) (.copy 0 0 (address next)) := by
  rw [root_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<7)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hpc : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute frontProgram (ticks+1) initial=some (callResult next result) := by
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
  change frontProgram[(beforeBlocks b).length+result.pc]?=some (.copy 0 0 (address next)) at hFetch
  have hReturn : execute frontProgram 1 (relocateState (beforeBlocks b).length result)=
      some (callResult next result) := by
    simp [execute,step,hFetch,callResult,relocateState]
  rw [execute_add,hTrace,Option.bind_some]
  exact hReturn

theorem root_at_instruction (b : ℕ) (instruction : Instruction) (hb : b<7)
    (hBlock : block b=[instruction]) : frontProgram[address b]?=some instruction := by
  rw [root_split b hb,←beforeBlocks_length b hb,hBlock]
  simpa only [List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks b) (afterBlocks b) instruction

theorem guard_execute (s : MachineState) (hp : s.pc=address 2) :
    execute frontProgram 1 s=some {s with pc:=if s.indices 114106<s.indices 114100 then address 3 else address 5} := by
  have hFetch:=root_at_instruction 2 (.indexBranchLT 114106 114100 (address 3) (address 5)) (by decide) rfl
  simp [execute,step,hp,hFetch]

theorem program_halted (s : MachineState) (hp : s.pc=address 6) : Halted frontProgram s := by
  change frontProgram[s.pc]?=some .halt
  rw [hp]
  exact root_at_instruction 6 .halt (by decide) rfl

theorem finish_correct (s : MachineState) (hp : s.pc=0) (hz : s.indices 114109=0) :
    execute finishProgram 1 s=some {s with pc:=1,indices:=Function.update s.indices 31 (s.indices 114108)} ∧
      Halted finishProgram {s with pc:=1,indices:=Function.update s.indices 31 (s.indices 114108)} := by
  simp [execute,step,finishProgram,hp,hz,Halted]

theorem address_zero : address 0=0 := rfl

end NLAIndividualReferenceSelectorFrontProgram
end
