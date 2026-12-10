module

public import SpectralRegularisation.Implementation.QuotientFFTProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAQuotientFFTProgram

def callResult (half power : Program) (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address half power b) s) (address half power next)

theorem program_at_call (half power : Program) (b next : ℕ) (kernel : Program) (hb : b < 12)
    (hBlock : block half power b=call half power b next kernel) :
    fftProgram half power=embedProgram (beforeBlocks half power b) kernel (afterBlocks half power b)
      (.copy 0 0 (address half power next)) := by
  rw [program_split half power b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length half power b hb]

theorem execute_call (half power : Program) (b next : ℕ) (kernel : Program) (hb : b < 12)
    (hBlock : block half power b=call half power b next kernel) (initial result : MachineState)
    (hp : initial.pc=address half power b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (fftProgram half power) (ticks+1) initial=some (callResult half power b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks half power b).length start=initial := by
    rw [beforeBlocks_length half power b hb]
    change {initial with pc:=address half power b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks half power b) kernel (afterBlocks half power b)
    (.copy 0 0 (address half power next)) ticks start result he
  rw [←program_at_call half power b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks half power b) kernel (afterBlocks half power b)
    (.copy 0 0 (address half power next)) result hh
  rw [←program_at_call half power b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length half power b hb] using
    NLAToomDFSController.copy_self_execute (fftProgram half power)
      (relocateState (beforeBlocks half power b).length result) (address half power next) hFetch

def prepared (half power : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
  callResult half power b next (run xs {s with pc:=0})

theorem setup_execution (half power : Program) (b next : ℕ) (xs : List Assignment) (hb : b < 12)
    (hBlock : block half power b=call half power b next (program xs)) (s : MachineState)
    (hp : s.pc=address half power b) :
    execute (fftProgram half power) (xs.length+1) s=some (prepared half power b next xs s) := by
  have h:=program_correct xs {s with pc:=0} rfl
  exact execute_call half power b next (program xs) hb hBlock s _ hp xs.length h.1 h.2.1

theorem prepared_memory (half power : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared half power b next xs s).memory=s.memory := run_memory xs {s with pc:=0}

theorem prepared_reals (half power : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared half power b next xs s).registers=s.registers := run_reals xs {s with pc:=0}

theorem prepared_index (half power : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared half power b next xs s).indices i=(run xs {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem program_halted (half power : Program) (s : MachineState) (hp : s.pc=address half power 11) :
    Halted (fftProgram half power) s := by
  change (fftProgram half power)[s.pc]?=some .halt
  rw [hp,program_split half power 11 (by decide),←beforeBlocks_length half power 11 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks half power 11) (afterBlocks half power 11) .halt

end NLAQuotientFFTCalls
