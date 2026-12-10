module

public import SpectralRegularisation.Implementation.RootSeedMonicTableProgramWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedMonicTableMachine
open DeterministicSpectralRegularisation

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute monicProgram 7 s=some (setupState s) :=by
  simp [execute,step,monicProgram,setupState,hpc,Function.update_apply]

theorem setup_data (s : MachineState) : LoopData s (setupState s) 0 :=by
  constructor
  · rfl
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · simp [setupState,Function.update_apply]
  · intro i hi;omega
  · intro addr haddr;rfl
  · intro i hi
    simp [setupState,Function.update_apply,show i ≠ 1 by omega,show i ≠ 2 by omega,
      show i ≠ 3 by omega,show i ≠ 4 by omega,show i ≠ 17 by omega,show i ≠ 18 by omega]
  · intro r hr
    simp [setupState,Function.update_apply,show r ≠ 2 by omega]

theorem step_execute {initial s : MachineState} {j : ℕ} (h : LoopData initial s j)
    (hj : j < initial.indices 0) :
    execute monicProgram 13 s=some (nextState initial s j) :=by
  simp [execute,step,monicProgram,nextState,writePair,h.pc,h.count,h.counter,h.one,h.two,
    h.readPointer,h.writePointer,h.zero,hj,NLAPolynomialDegree.readComplex,Function.update_apply]

theorem exit_execute {initial s : MachineState}
    (h : LoopData initial s (initial.indices 0)) :
    execute monicProgram 6 s=some (exitState initial s) ∧ Halted monicProgram (exitState initial s) :=by
  constructor
  · simp [execute,step,monicProgram,exitState,writePair,h.pc,h.count,h.counter,h.one,
      h.writePointer,Function.update_apply]
  · rfl

end NLARootSeedMonicTableMachine
end
