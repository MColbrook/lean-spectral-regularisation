module

/- Attributed higher-client port of ReferenceCauchyPencilPairCallsWork; original guarded
source SHA256 bb1712acccb732871a90f144a67d14f527acea5db535f2f7c6154ba349b9a5b1. Actual
polynomial execution is retargeted to the proved quotient-FFT backend and fixed radix32
layout; all runtime dimensions, input norms, source bounds and output/frame meanings are
preserved. -/
public import SpectralRegularisation.Implementation.ToomDFSControllerWork
public import SpectralRegularisation.Implementation.FFTClientReferenceCauchyPencilPairProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientReferenceCauchyPencilPairCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAFFTClientReferenceCauchyPencilPairProgram

theorem program_at_call (radix b next : ℕ) (kernel : Program) (hb : b < 14)
    (hBlock : block radix b=call radix b next kernel) :
    pencilProgram radix=embedProgram (beforeBlocks radix b) kernel (afterBlocks radix b)
      (.copy 0 0 (address radix next)) := by
  rw [program_split radix b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length radix b hb]

def callResult (radix b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address radix b) s) (address radix next)

theorem execute_call (radix b next : ℕ) (kernel : Program) (hb : b < 14)
    (hBlock : block radix b=call radix b next kernel) (initial result : MachineState)
    (hp : initial.pc=address radix b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (pencilProgram radix) (ticks+1) initial=some (callResult radix b next result) := by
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
    NLAToomDFSController.copy_self_execute (pencilProgram radix)
      (relocateState (beforeBlocks radix b).length result) (address radix next) hFetch

def prepared (radix b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
  callResult radix b next (run xs {s with pc:=0})

theorem setup_execution (radix b next : ℕ) (xs : List Assignment) (hb : b < 14)
    (hBlock : block radix b=call radix b next (program xs)) (s : MachineState)
    (hp : s.pc=address radix b) :
    execute (pencilProgram radix) (xs.length+1) s=some (prepared radix b next xs s) := by
  have h:=program_correct xs {s with pc:=0} rfl
  exact execute_call radix b next (program xs) hb hBlock s _ hp xs.length h.1 h.2.1

theorem prepared_memory (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).memory=s.memory := run_memory xs {s with pc:=0}
theorem prepared_reals (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).registers=s.registers := run_reals xs {s with pc:=0}
theorem prepared_index (radix b next : ℕ) (xs : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared radix b next xs s).indices i=(run xs {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]
theorem prepared_high (radix b next : ℕ) (xs : List Assignment) (s : MachineState)
    (i : ℕ) (hOutside : ∀a ∈ xs,i≠destination a) :
    (prepared radix b next xs s).indices i=s.indices i := by
  rw [prepared_index]
  exact run_index_outside xs {s with pc:=0} i hOutside
theorem callResult_memory (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).memory=s.memory := rfl
theorem callResult_indices (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).indices=s.indices := rfl
theorem callResult_reals (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).registers=s.registers := rfl
theorem callResult_pc (radix b next : ℕ) (s : MachineState) :
    (callResult radix b next s).pc=address radix next := rfl
theorem prepared_pc (radix b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared radix b next xs s).pc=address radix next := rfl

theorem program_halted (radix : ℕ) (s : MachineState) (hp : s.pc=address radix 13) :
    Halted (pencilProgram radix) s := by
  change (pencilProgram radix)[s.pc]?=some .halt
  rw [hp,program_split radix 13 (by decide),←beforeBlocks_length radix 13 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks radix 13) (afterBlocks radix 13) .halt

end NLAFFTClientReferenceCauchyPencilPairCalls
