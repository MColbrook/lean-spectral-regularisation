module

public import SpectralRegularisation

@[expose] public section

/-! Fixed16-entry coordinate projection from an ordinary complex array
into two real arrays. Reuses the checked RAM instruction semantics and
counted-loop framework used by the previously reviewed integer-node client.
The loop performs eight row steps plus its counted bump and guard. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexProjectionMachine
open DeterministicSpectralRegularisation NLARealRegisterFrames

def projectProgram : Program := [
  .indexLiteral 1 0 1,.indexLiteral 5 1 2,
  .indexAdd 2 15 1 3,.indexAdd 3 16 1 4,.indexAdd 4 17 1 5,
  .indexBranchLT 1 0 6 15,
  .read 0 2 7,.write 3 0 8,.indexAdd 2 2 5 9,
  .read 0 2 10,.write 4 0 11,.indexAdd 2 2 5 12,
  .indexAdd 3 3 5 13,.indexAdd 4 4 5 14,.indexAdd 1 1 5 5,.halt]

def readyState (s : MachineState) : MachineState :=
  {s with pc:=5,indices:=Function.update (Function.update (Function.update
    (Function.update (Function.update s.indices 1 0) 5 1) 2 (s.indices 15))
    3 (s.indices 16)) 4 (s.indices 17)}

def rowState (s : MachineState) (z : ℂ) : MachineState :=
  {s with
    pc:=14
    indices:=Function.update (Function.update
      (Function.update s.indices 2 (s.indices 2+2)) 3 (s.indices 3+1)) 4 (s.indices 4+1)
    registers:=Function.update s.registers 0 z.im
    memory:=Function.update (Function.update s.memory (s.indices 3) z.re) (s.indices 4) z.im}

theorem projectProgram_length : projectProgram.length=16 := rfl

theorem setup_execute (s : MachineState) (hpc : s.pc=0) :
    execute projectProgram 5 s=some (readyState s) := by
  simp [execute,step,projectProgram,readyState,hpc]

theorem row_execute (s : MachineState) (z : ℂ) (hpc : s.pc=6) (hOne : s.indices 5=1)
    (hRe : s.memory (s.indices 2)=z.re) (hIm : s.memory (s.indices 2+1)=z.im)
    (hReadSeparate : s.indices 2+1≠s.indices 3) :
    execute projectProgram 8 s=some (rowState s z) := by
  simp [execute,step,projectProgram,rowState,hpc,hOne,hRe,hIm,hReadSeparate]

theorem row_counts (s : MachineState) (z : ℂ) :
    (rowState s z).indices 0=s.indices 0 ∧ (rowState s z).indices 1=s.indices 1 ∧
      (rowState s z).indices 5=s.indices 5 := by
  simp [rowState]

theorem project_index_writes : programIndexWritesBelow projectProgram 6 := by
  unfold programIndexWritesBelow
  decide

theorem project_real_writes : programRealWritesBelow projectProgram 1 := by
  unfold programRealWritesBelow
  decide

theorem project_keeps_count : programKeepsIndex projectProgram 0 := by
  unfold programKeepsIndex
  decide

theorem project_halted (s : MachineState) (hpc : s.pc=15) : Halted projectProgram s := by
  simp [Halted,projectProgram,hpc]

end NLAComplexProjectionMachine
end
