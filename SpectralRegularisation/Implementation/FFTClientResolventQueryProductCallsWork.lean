module

/- Attributed actual arbitrary-query cofactor consumer port of
ResolventQueryProductCallsWork; original source SHA256
47bb8675958c73bd4bac7769b1aa98b5e4e4e4dfb10ab2249915807fadafc1ff. Actual polynomial calls
use the verified fixed32 FFT backend. The internal compile-time radix threshold is 32; every
runtime dimension, independent rank, zero dimension, repeated query, source span, Away
premise, physical value and original frame is retained. -/
public import SpectralRegularisation.Implementation.FFTClientResolventQueryProductProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientResolventQueryProductCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientResolventQueryProductProgram

theorem program_at_call (onLeft : Bool) (radix b next : ℕ) (kernel : Program) (hb : b<5)
    (hBlock : block onLeft radix b=call onLeft radix b next kernel) :
    productTableProgram onLeft radix=embedProgram (beforeBlocks onLeft radix b) kernel (afterBlocks onLeft radix b)
      (.copy 0 0 (address onLeft radix next)) := by
  rw [program_split onLeft radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length onLeft radix b hb]

def callResult (onLeft : Bool) (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address onLeft radix b) s) (address onLeft radix next)

theorem execute_call (onLeft : Bool) (radix b next : ℕ) (kernel : Program) (hb : b<5)
    (hBlock : block onLeft radix b=call onLeft radix b next kernel) (initial result : MachineState)
    (hp : initial.pc=address onLeft radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (productTableProgram onLeft radix) (ticks+1) initial=some (callResult onLeft radix b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks onLeft radix b).length start=initial := by
    rw [beforeBlocks_length onLeft radix b hb]
    change {initial with pc:=address onLeft radix b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks onLeft radix b) kernel (afterBlocks onLeft radix b)
    (.copy 0 0 (address onLeft radix next)) ticks start result he
  rw [←program_at_call onLeft radix b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks onLeft radix b) kernel (afterBlocks onLeft radix b)
    (.copy 0 0 (address onLeft radix next)) result hh
  rw [←program_at_call onLeft radix b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length onLeft radix b hb] using
    NLAToomDFSController.copy_self_execute (productTableProgram onLeft radix)
      (relocateState (beforeBlocks onLeft radix b).length result) (address onLeft radix next) hFetch

def prepared (onLeft : Bool) (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) : MachineState :=
  callResult onLeft radix b next (run assignments {s with pc:=0})

theorem setup_execution (onLeft : Bool) (radix b next : ℕ) (assignments : List Assignment) (hb : b<5)
    (hBlock : block onLeft radix b=call onLeft radix b next (program assignments)) (s : MachineState)
    (hp : s.pc=address onLeft radix b) :
    execute (productTableProgram onLeft radix) (assignments.length+1) s=some (prepared onLeft radix b next assignments s) := by
  have h:=program_correct assignments {s with pc:=0} rfl
  exact execute_call onLeft radix b next (program assignments) hb hBlock s _ hp assignments.length h.1 h.2.1

theorem prepared_memory (onLeft : Bool) (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared onLeft radix b next assignments s).memory=s.memory := run_memory assignments {s with pc:=0}

theorem prepared_reals (onLeft : Bool) (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) :
    (prepared onLeft radix b next assignments s).registers=s.registers := run_reals assignments {s with pc:=0}

theorem prepared_index (onLeft : Bool) (radix b next : ℕ) (assignments : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared onLeft radix b next assignments s).indices i=(run assignments {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem prepared_high (onLeft : Bool) (radix b next : ℕ) (assignments : List Assignment) (s : MachineState)
    (i : ℕ) (hOutside : ∀ a∈assignments,i≠destination a) :
    (prepared onLeft radix b next assignments s).indices i=s.indices i := by
  rw [prepared_index]
  exact run_index_outside assignments {s with pc:=0} i hOutside

theorem program_halted (onLeft : Bool) (radix : ℕ) (s : MachineState) (hp : s.pc=address onLeft radix 4) :
    Halted (productTableProgram onLeft radix) s := by
  change (productTableProgram onLeft radix)[s.pc]?=some .halt
  rw [hp,program_split onLeft radix 4 (by decide),←beforeBlocks_length onLeft radix 4 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks onLeft radix 4) (afterBlocks onLeft radix 4) .halt

end NLAFFTClientResolventQueryProductCalls
