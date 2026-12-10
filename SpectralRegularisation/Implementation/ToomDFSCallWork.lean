module

/- Exact charged calls inside the fixed shared controller. -/
public import SpectralRegularisation.Implementation.ToomDFSControllerWork

@[expose] public section

noncomputable section
namespace NLAToomDFSCall
open DeterministicSpectralRegularisation NLAToomDFSController

def callResult (k b next : ℕ) (s : MachineState) : MachineState :=
  jumpState (relocateState (address k b) s) (address k next)

/-- A proved source trace ending at its halt is embedded in the actual
    controller, then its one ordinary fixed-label copy-self jump is executed. -/
theorem execute_call (k b next : ℕ) (kernel : Program) (hb : b < 28)
    (hBlock : block k b = call k b next kernel) (s result : MachineState)
    (hpc : s.pc = address k b) (steps : ℕ)
    (he : execute kernel steps {s with pc := 0} = some result) (hh : Halted kernel result) :
    execute (controller k) (steps+1) s = some (callResult k b next result) := by
  let source : MachineState := {s with pc := 0}
  have hProgram := controller_at_call k b next kernel hb hBlock
  have hStart : relocateState (beforeBlocks k b).length source = s := by
    cases s
    simp_all only [source,relocateState,Nat.add_zero,beforeBlocks_length k b hb]
  have hTrace := embedProgram_execute (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) steps source result he
  have hFetch := embedProgram_halt_target (beforeBlocks k b) kernel (afterBlocks k b)
    (.copy 0 0 (address k next)) result hh
  rw [hStart,←hProgram] at hTrace
  rw [←hProgram] at hFetch
  rw [execute_add,hTrace,Option.bind_some]
  simpa only [beforeBlocks_length k b hb,callResult] using
    copy_self_execute (controller k) (relocateState (beforeBlocks k b).length result)
      (address k next) hFetch

end NLAToomDFSCall
