module

public import SpectralRegularisation.Implementation.QuotientFFTStageProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAQuotientFFTStageCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAQuotientFFTStageProgram

def callResult (leaf : Program) (b next : ℕ) (s : MachineState) : MachineState :=
  NLAToomDFSController.jumpState (relocateState (address leaf b) s) (address leaf next)

theorem program_at_call (leaf : Program) (b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block leaf b=call leaf b next kernel) :
    stageProgram leaf=embedProgram (beforeBlocks leaf b) kernel (afterBlocks leaf b)
      (.copy 0 0 (address leaf next)) := by
  rw [program_split leaf b hb,hBlock]
  simp only [call,embedProgram,beforeBlocks_length leaf b hb]

theorem execute_call (leaf : Program) (b next : ℕ) (kernel : Program) (hb : b < 10)
    (hBlock : block leaf b=call leaf b next kernel) (initial result : MachineState)
    (hp : initial.pc=address leaf b) (ticks : ℕ)
    (he : execute kernel ticks {initial with pc:=0}=some result) (hh : Halted kernel result) :
    execute (stageProgram leaf) (ticks+1) initial=some (callResult leaf b next result) := by
  let start : MachineState:={initial with pc:=0}
  have hStart : relocateState (beforeBlocks leaf b).length start=initial := by
    rw [beforeBlocks_length leaf b hb]
    change {initial with pc:=address leaf b+0}=initial
    rw [Nat.add_zero,←hp]
  have hRun:=embedProgram_execute (beforeBlocks leaf b) kernel (afterBlocks leaf b)
    (.copy 0 0 (address leaf next)) ticks start result he
  rw [←program_at_call leaf b next kernel hb hBlock,hStart] at hRun
  have hFetch:=embedProgram_halt_target (beforeBlocks leaf b) kernel (afterBlocks leaf b)
    (.copy 0 0 (address leaf next)) result hh
  rw [←program_at_call leaf b next kernel hb hBlock] at hFetch
  rw [execute_add,hRun,Option.bind_some]
  simpa only [callResult,beforeBlocks_length leaf b hb] using
    NLAToomDFSController.copy_self_execute (stageProgram leaf)
      (relocateState (beforeBlocks leaf b).length result) (address leaf next) hFetch

def prepared (leaf : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) : MachineState :=
  callResult leaf b next (run xs {s with pc:=0})

theorem setup_execution (leaf : Program) (b next : ℕ) (xs : List Assignment) (hb : b < 10)
    (hBlock : block leaf b=call leaf b next (program xs)) (s : MachineState)
    (hp : s.pc=address leaf b) :
    execute (stageProgram leaf) (xs.length+1) s=some (prepared leaf b next xs s) := by
  have h:=program_correct xs {s with pc:=0} rfl
  exact execute_call leaf b next (program xs) hb hBlock s _ hp xs.length h.1 h.2.1

theorem prepared_memory (leaf : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared leaf b next xs s).memory=s.memory := run_memory xs {s with pc:=0}

theorem prepared_reals (leaf : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) :
    (prepared leaf b next xs s).registers=s.registers := run_reals xs {s with pc:=0}

theorem prepared_index (leaf : Program) (b next : ℕ) (xs : List Assignment) (s : MachineState) (i : ℕ) :
    (prepared leaf b next xs s).indices i=(run xs {s with pc:=0}).indices i := by
  dsimp only [prepared,callResult,relocateState,NLAToomDFSController.jumpState]

theorem program_halted (leaf : Program) (s : MachineState) (hp : s.pc=address leaf 9) :
    Halted (stageProgram leaf) s := by
  change (stageProgram leaf)[s.pc]?=some .halt
  rw [hp,program_split leaf 9 (by decide),←beforeBlocks_length leaf 9 (by decide)]
  simpa only [block,List.append_assoc,List.singleton_append] using
    instruction_at_prefix (beforeBlocks leaf 9) (afterBlocks leaf 9) .halt

end NLAQuotientFFTStageCalls
