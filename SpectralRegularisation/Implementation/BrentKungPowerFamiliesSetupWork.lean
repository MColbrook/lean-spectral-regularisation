module

public import SpectralRegularisation.Implementation.BrentKungPowerFamiliesProgramWork

@[expose] public section

noncomputable section
namespace NLABrentKungPowerFamiliesSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABrentKungPowerFamiliesProgram

theorem setup_execution (radix b next : ℕ) (args : List Assignment) (hb : b<12)
    (hBlock : block radix b=call radix b next (program args)) (s : MachineState)
    (hpc : s.pc=address radix b) :
    execute (familiesProgram radix) (args.length+1) s=some (prepared radix b next args s) := by
  obtain ⟨he,hh,hp⟩ := program_correct args {s with pc := 0} rfl
  exact execute_call radix b next (program args) hb hBlock s _ hpc args.length he hh

theorem prepared_memory (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).memory=s.memory := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_memory]

theorem prepared_registers (radix b next : ℕ) (args : List Assignment) (s : MachineState) :
    (prepared radix b next args s).registers=s.registers := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  rw [run_reals]

theorem prepared_index (radix b next r : ℕ) (args : List Assignment) (s : MachineState)
    (hOut : ∀ a∈args,r≠destination a) :
    (prepared radix b next args s).indices r=s.indices r := by
  dsimp only [prepared,callResult,NLAToomDFSController.jumpState,relocateState]
  exact run_index_outside args {s with pc := 0} r hOut

end NLABrentKungPowerFamiliesSetup
