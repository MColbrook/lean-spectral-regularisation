module

/- Attributed higher-client port of BatchIdentityMinusCallsWork; original guarded source
SHA256 934d461ac0f33562c048139b5669e32c979c4b0efb52037fa910f346c62281bb. Actual polynomial
execution is retargeted to the proved quotient-FFT backend and fixed radix32 layout; all
runtime dimensions, input norms, source bounds and output/frame meanings are preserved. -/
public import SpectralRegularisation.Implementation.FFTClientBatchIdentityMinusProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientBatchIdentityMinusCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientBatchIdentityMinusProgram

theorem program_at_call (b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block b=call b next kernel) :
    batchProgram=embedProgram (beforeBlocks b) kernel (afterBlocks b)
      (.copy 0 0 (address next)) := by
  rw [program_split b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length b hb]

def callResult (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address b) s) (address next)

theorem execute_call (b next : ℕ) (kernel : Program) (hb : b<12)
    (hBlock : block b=call b next kernel) (initial result : MachineState)
    (hp : initial.pc=address b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (batchProgram) (ticks+1) initial=some (callResult b next result) := by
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
    NLAToomDFSController.copy_self_execute (batchProgram)
      (relocateState (beforeBlocks b).length result) (address next) hFetch

def prepared (b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult b next (run assignments {s with pc:=0})

theorem setup_execution (b next : ℕ) (assignments : List Assignment) (hb : b<12)
    (hBlock : block b=call b next (program assignments)) (s : MachineState)
    (hp : s.pc=address b) :
    execute (batchProgram) (assignments.length+1) s=some (prepared b next assignments s) := by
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

theorem program_halted (s : MachineState) (hp : s.pc=address 11) :
    Halted (batchProgram) s := by
  change (batchProgram)[s.pc]?=some .halt
  rw [hp,program_split 11 (by decide),←beforeBlocks_length 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks 11) (afterBlocks 11) .halt

end NLAFFTClientBatchIdentityMinusCalls
