module

public import SpectralRegularisation

@[expose] public section

/-! An actual eight-instruction base-two ceiling-count program.
Input is REAL0=x; all natural scratch is initialized internally. It uses
ordinary real comparison/multiplication and natural increment, with the
comparison and every loop instruction charged. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRealDyadicCount
open DeterministicSpectralRegularisation

def countProgram : Program := [
  .indexLiteral 1 1 1,.indexLiteral 0 0 2,
  .literal 2 2 3,.literal 1 1 4,
  .branchLT 1 0 5 7,.mul 1 1 2 6,.indexAdd 0 0 1 4,.halt]

def atCount (initial : MachineState) (pc k : ℕ) : MachineState :=
  {initial with
    pc := pc
    indices :=Function.update (Function.update initial.indices 1 1) 0 k
    registers :=Function.update (Function.update initial.registers 2 2) 1 ((2:ℝ)^k)}

theorem countProgram_length : countProgram.length=8 := rfl

theorem count_setup (initial : MachineState) (hp : initial.pc=0) :
    execute countProgram 4 initial=some (atCount initial 4 0) := by
  simp [execute,step,countProgram,hp,atCount,Function.update_apply]

theorem count_grow (initial : MachineState) (k : ℕ)
    (h : (2:ℝ)^k < initial.registers 0) :
    execute countProgram 3 (atCount initial 4 k)=some (atCount initial 4 (k+1)) := by
  simp [execute,step,countProgram,atCount,h,Function.update_apply,pow_succ]

theorem count_finish (initial : MachineState) (k : ℕ)
    (h : initial.registers 0 ≤ (2:ℝ)^k) :
    execute countProgram 1 (atCount initial 4 k)=some (atCount initial 7 k) ∧
      Halted countProgram (atCount initial 7 k) := by
  simp [execute,step,countProgram,atCount,not_lt.mpr h,Halted]

theorem atCount_values (initial : MachineState) (pc k : ℕ) :
    (atCount initial pc k).indices 0=k ∧ (atCount initial pc k).indices 1=1 ∧
      (atCount initial pc k).registers 1=(2:ℝ)^k ∧
      (atCount initial pc k).registers 2=2 ∧
      (atCount initial pc k).registers 0=initial.registers 0 := by
  simp [atCount]

theorem atCount_frames (initial : MachineState) (pc k : ℕ) :
    (atCount initial pc k).memory=initial.memory ∧
      (∀ i, 2 ≤ i → (atCount initial pc k).indices i=initial.indices i) ∧
      (∀ i, 3 ≤ i → (atCount initial pc k).registers i=initial.registers i) := by
  refine ⟨rfl,?_,?_⟩
  · intro i hi
    simp [atCount,show i ≠ 0 by omega,show i ≠ 1 by omega]
  · intro i hi
    simp [atCount,show i ≠ 1 by omega,show i ≠ 2 by omega]

end NLARootRealDyadicCount
end
