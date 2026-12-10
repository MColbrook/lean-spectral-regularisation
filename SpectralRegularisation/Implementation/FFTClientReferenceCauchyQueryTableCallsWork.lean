module

/- Attributed actual arbitrary-query cofactor consumer port of
ReferenceCauchyQueryTableCallsWork; original source SHA256
6a84d0ee078e6cfe55ef8dc48e0a9e121126cd8e4427b849f8ce7e5d4c2ca3b1. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyQueryTableProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyQueryTableCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientReferenceCauchyQueryTableProgram

theorem program_at_call (radix b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block radix b=call radix b next kernel) :
    tableProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [program_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hp : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (tableProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks radix b).length start=initial := by
    rw [beforeBlocks_length radix b hb]
    change {initial with pc:=address radix b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) ticks start result he
  rw [←program_at_call radix b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks radix b) kernel (afterBlocks radix b)
    (.copy 0 0 (address radix next)) result hh
  rw [←program_at_call radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length radix b hb] using
    NLAToomDFSController.copy_self_execute (tableProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

def prepared (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run assignments {s with pc:=0})

theorem setup_execution (radix b next : ℕ) (assignments : List Assignment) (hb : b<12)
    (hBlock : block radix b=call radix b next (program assignments)) (s : MachineState)
    (hp : s.pc=address radix b) :
    execute (tableProgram radix) (assignments.length+1) s=some (prepared radix b next assignments s) := by
  have h:=program_correct assignments {s with pc:=0} rfl
  exact execute_call radix b next (program assignments) hb hBlock s _ hp assignments.length h.1 h.2.1

theorem prepared_memory (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b next assignments s).memory=s.memory := run_memory assignments {s with pc:=0}

theorem prepared_reals (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared radix b next assignments s).registers=s.registers := run_reals assignments {s with pc:=0}

theorem prepared_index (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared radix b next assignments s).indices i=(run assignments {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem prepared_high (radix b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (i : ℕ) (hOutside : ∀ a∈assignments,i≠destination a) :
    (prepared radix b next assignments s).indices i=s.indices i := by
  rw [prepared_index]
  exact run_index_outside assignments {s with pc:=0} i hOutside

theorem program_halted (radix : ℕ) (s : MachineState) (hp : s.pc=address radix 11) :
    Halted (tableProgram radix) s := by
  change (tableProgram radix)[s.pc]?=some .halt
  rw [hp,program_split radix 11 (by decide),←beforeBlocks_length radix 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 11) (afterBlocks radix 11) .halt

end NLAFFTClientReferenceCauchyQueryTableCalls
