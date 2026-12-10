module

public import SpectralRegularisation.Implementation.QuotientProductDFSProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientProductDFSCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAQuotientProductDFSProgram

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem callResult_memory (b next : ℕ) (s : MachineState) : (callResult b next s).memory=s.memory := rfl
theorem callResult_indices (b next : ℕ) (s : MachineState) : (callResult b next s).indices=s.indices := rfl
theorem callResult_reals (b next : ℕ) (s : MachineState) : (callResult b next s).registers=s.registers := rfl

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b < 40)
    (hBlock : block b=call b next kernel) :
    dfsProgram =embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b < 40)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (dfsProgram ) (ticks+1) initial=some (callResult b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks b).length start=initial := by
    rw [beforeBlocks_length b hb]
    change {initial with pc:=address b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) ticks start result he
  rw [←program_at_call b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks b) kernel (afterBlocks b)
    (.copy 0 0 (address next)) result hh
  rw [←program_at_call b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length b hb] using
    NLAToomDFSController.copy_self_execute (dfsProgram )
      (relocateState (beforeBlocks b).length result) (address next) hFetch

def prepared (b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
  callResult b next (run xs {s with pc:=0})

theorem setup_execution (b next : ℕ) (xs : List Assignment) (hb : b < 40)
    (hBlock : block b=call b next (program xs)) (s : MachineState)
    (hp : s.pc=address b) :
    execute (dfsProgram ) (xs.length+1) s=some (prepared b next xs s) := by
  have h:=program_correct xs {s with pc:=0} rfl
  exact execute_call b next (program xs) hb hBlock s _ hp xs.length h.1 h.2.1

theorem prepared_memory (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared b next xs s).memory=s.memory := run_memory xs {s with pc:=0}

theorem prepared_reals (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared b next xs s).registers=s.registers := run_reals xs {s with pc:=0}

theorem prepared_index (b next : ℕ) (xs : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared b next xs s).indices i=(run xs {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem program_halted (s : MachineState) (hp : s.pc=address 39) :
    Halted (dfsProgram ) s := by
  change (dfsProgram )[s.pc]?=some .halt
  rw [hp,program_split 39 (by decide),←beforeBlocks_length 39 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 39) (afterBlocks 39) .halt


theorem program_at_instruction (b : ℕ) (ins : Instruction) (hb : b<40)
    (hBlock : block b=[ins]) : dfsProgram[address b]?=some ins := by
  rw [program_split b hb,hBlock,←beforeBlocks_length b hb]
  simpa only [List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks b) (afterBlocks b) ins

theorem branch_execution (b left right yes no : ℕ) (hb : b<40)
    (hBlock : block b=[.indexBranchLT left right yes no]) (s : MachineState)
    (hp : s.pc=address b) :
    execute dfsProgram 1 s=some {s with pc:=if s.indices left<s.indices right then yes else no} := by
  have hf : dfsProgram[s.pc]?=some (.indexBranchLT left right yes no) := by
    rw [hp];exact program_at_instruction b _ hb hBlock
  simp [execute,step,hf]

theorem increment_execution (b dst left right next : ℕ) (hb : b<40)
    (hBlock : block b=[.indexAdd dst left right next]) (s : MachineState)
    (hp : s.pc=address b) :
    execute dfsProgram 1 s=some {s with pc:=next, indices:=Function.update s.indices dst (s.indices left+s.indices right)} := by
  have hf : dfsProgram[s.pc]?=some (.indexAdd dst left right next) := by
    rw [hp];exact program_at_instruction b _ hb hBlock
  simp [execute,step,hf]

def storedCounter (s : MachineState) : MachineState :=
 {s with pc:=2,registers:=Function.update s.registers 0 (s.indices 73106:ℝ), memory:=Function.update s.memory (s.indices 73120) (s.indices 73106:ℝ)}

theorem storeCounter_correct (s : MachineState) (hp : s.pc=0) :
    execute storeCounterProgram 2 s=some (storedCounter s) ∧
      Halted storeCounterProgram (storedCounter s) := by
  constructor
  · simp [execute,step,storeCounterProgram,storedCounter,hp]
  · change storeCounterProgram[2]?=some .halt
    rfl

def readCounter (s : MachineState) : MachineState :=
 {s with pc:=1,registers:=Function.update s.registers 0 (s.memory (s.indices 73120))}

theorem readCounter_correct (s : MachineState) (hp : s.pc=0) :
    execute readCounterProgram 1 s=some (readCounter s) ∧
      Halted readCounterProgram (readCounter s) := by
  constructor
  · simp [execute,step,readCounterProgram,readCounter,hp]
  · change readCounterProgram[1]?=some .halt
    rfl

end NLAQuotientProductDFSCalls
