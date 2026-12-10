module

/- Attributed higher-client port of OrdinaryRectangularProductCallsWork; original guarded
source SHA256 01c8ce365a2bea2c5696b4b7f108ae12de579cd6893922e1c29b34409c2ca2c7. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.FFTClientOrdinaryRectangularProductProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientOrdinaryRectangularProductCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientOrdinaryRectangularProductProgram

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block b=call b next kernel) :
    matrixProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<10)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (matrixProgram) (ticks+1) initial=some (callResult b next result) := by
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
    NLAToomDFSController.copy_self_execute (matrixProgram)
      (relocateState (beforeBlocks b).length result) (address next) hFetch

def prepared (b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult b next (run assignments {s with pc:=0})

theorem setup_execution (b next : ℕ) (assignments : List Assignment) (hb : b<10)
    (hBlock : block b=call b next (program assignments)) (s : MachineState)
    (hp : s.pc=address b) :
    execute (matrixProgram) (assignments.length+1) s=some (prepared b next assignments s) := by
  have h:=program_correct assignments {s with pc:=0} rfl
  exact execute_call b next (program assignments) hb hBlock s _ hp assignments.length h.1 h.2.1

theorem prepared_memory (b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared b next assignments s).memory=s.memory := run_memory assignments {s with pc:=0}

theorem prepared_reals (b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared b next assignments s).registers=s.registers := run_reals assignments {s with pc:=0}

theorem prepared_index (b next : ℕ) (assignments : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared b next assignments s).indices i=(run assignments {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem prepared_high (b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (i : ℕ) (hOutside : ∀ a∈assignments,i≠destination a) :
    (prepared b next assignments s).indices i=s.indices i := by
  rw [prepared_index]
  exact run_index_outside assignments {s with pc:=0} i hOutside

theorem program_halted (s : MachineState) (hp : s.pc=address 9) :
    Halted (matrixProgram) s := by
  change (matrixProgram)[s.pc]?=some .halt
  rw [hp,program_split 9 (by decide),←beforeBlocks_length 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 9) (afterBlocks 9) .halt

end NLAFFTClientOrdinaryRectangularProductCalls
