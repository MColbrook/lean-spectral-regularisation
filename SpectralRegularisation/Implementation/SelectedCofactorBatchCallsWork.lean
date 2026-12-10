module

public import SpectralRegularisation.Implementation.GeneralRectangularProductCallsWork
public import SpectralRegularisation.Implementation.SelectedCofactorBatchProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLASelectedCofactorBatchCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLASelectedCofactorBatchProgram

theorem program_at_call (column : Bool) (b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block column b=call column b next kernel) :
    batchProgram column=embedProgram (beforeBlocks column b) kernel (afterBlocks column b)
      (.copy 0 0 (address column next)) := by
  rw [program_split column b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length column b hb]

def callResult (column : Bool) (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address column b) s) (address column next)

theorem execute_call (column : Bool) (b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block column b=call column b next kernel) (initial result : MachineState)
    (hp : initial.pc=address column b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (batchProgram column) (ticks+1) initial=some (callResult column b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks column b).length start=initial := by
    rw [beforeBlocks_length column b hb]
    change {initial with pc:=address column b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks column b) kernel (afterBlocks column b)
    (.copy 0 0 (address column next)) ticks start result he
  rw [←program_at_call column b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks column b) kernel (afterBlocks column b)
    (.copy 0 0 (address column next)) result hh
  rw [←program_at_call column b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length column b hb] using
    NLAToomDFSController.copy_self_execute (batchProgram column)
      (relocateState (beforeBlocks column b).length result) (address column next) hFetch

def prepared (column : Bool) (b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult column b next (run assignments {s with pc:=0})

theorem setup_execution (column : Bool) (b next : ℕ) (assignments : List Assignment) (hb : b<10)
    (hBlock : block column b=call column b next (program assignments)) (s : MachineState)
    (hp : s.pc=address column b) :
    execute (batchProgram column) (assignments.length+1) s=some (prepared column b next assignments s) := by
  have h:=program_correct assignments {s with pc:=0} rfl
  exact execute_call column b next (program assignments) hb hBlock s _ hp assignments.length h.1 h.2.1

theorem prepared_memory (column : Bool) (b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared column b next assignments s).memory=s.memory := run_memory assignments {s with pc:=0}

theorem prepared_reals (column : Bool) (b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared column b next assignments s).registers=s.registers := run_reals assignments {s with pc:=0}

theorem prepared_index (column : Bool) (b next : ℕ) (assignments : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared column b next assignments s).indices i=(run assignments {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem prepared_high (column : Bool) (b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (i : ℕ) (hOutside : ∀ a∈assignments,i≠destination a) :
    (prepared column b next assignments s).indices i=s.indices i := by
  rw [prepared_index]
  exact run_index_outside assignments {s with pc:=0} i hOutside

theorem program_halted (column : Bool) (s : MachineState) (hp : s.pc=address column 9) :
    Halted (batchProgram column) s := by
  change (batchProgram column)[s.pc]?=some .halt
  rw [hp,program_split column 9 (by decide),←beforeBlocks_length column 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks column 9) (afterBlocks column 9) .halt

end NLASelectedCofactorBatchCalls
