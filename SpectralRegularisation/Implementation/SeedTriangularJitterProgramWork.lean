module

public import SpectralRegularisation

@[expose] public section

/-! Fixed ordinary in-place real diagonal shift, and exact second-step
computation by the model's charged indexToReal instruction.
Raw ABI Nat100000=n,Nat100001=matrixbase,REAL190=step. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedTriangularJitterProgram
open DeterministicSpectralRegularisation

def diagonalShiftProgram : Program := [
  .indexLiteral 100190 0 1,.indexLiteral 100191 1 2,.indexLiteral 100192 2 3,
  .indexLiteral 100100 0 4,.indexAdd 100101 100001 100190 5,
  .indexMul 100102 100000 100192 6,.indexAdd 100103 100102 100192 7,
  .literal 191 0 8,.indexBranchLT 100100 100000 9 15,
  .read 192 100101 10,.add 192 192 191 11,.write 100101 192 12,
  .add 191 191 190 13,.indexAdd 100101 100101 100103 14,
  .indexAdd 100100 100100 100191 8,.halt]

def ready (s : MachineState) : MachineState :=
  let ix:=Function.update s.indices 100190 0
  let ix:=Function.update ix 100191 1
  let ix:=Function.update ix 100192 2
  let ix:=Function.update ix 100100 0
  let ix:=Function.update ix 100101 (s.indices 100001)
  let ix:=Function.update ix 100102 (2*s.indices 100000)
  let ix:=Function.update ix 100103 (2*s.indices 100000+2)
  {s with
    pc:=8
    indices:=ix
    registers:=Function.update s.registers 191 0}

def bodyResult (s : MachineState) : MachineState :=
  let p:=s.indices 100101
  let rr:=Function.update s.registers 192 (s.memory p+s.registers 191)
  let rr:=Function.update rr 191 (s.registers 191+s.registers 190)
  let ix:=Function.update s.indices 100101 (p+s.indices 100103)
  let ix:=Function.update ix 100100 (s.indices 100100+s.indices 100191)
  {s with
    pc:=8
    indices:=ix
    registers:=rr
    memory:=Function.update s.memory p (s.memory p+s.registers 191)}

def stepProgram : Program := [
  .indexToReal 180 100000 1,.literal 181 8 2,.mul 182 180 181 3,
  .div 190 90000 182 4,.halt]

def stepResult (s : MachineState) : MachineState :=
  let rr:=Function.update s.registers 180 (s.indices 100000:ℝ)
  let rr:=Function.update rr 181 8
  let rr:=Function.update rr 182 ((s.indices 100000:ℝ)*8)
  let rr:=Function.update rr 190 (s.registers 90000/((s.indices 100000:ℝ)*8))
  {s with pc:=4,registers:=rr}

theorem diagonalShiftProgram_length : diagonalShiftProgram.length=16 := rfl

theorem stepProgram_length : stepProgram.length=5 := rfl

theorem setup_execute (s : MachineState) (hp : s.pc=0) :
    execute diagonalShiftProgram 8 s=some (ready s) := by
  simp [execute,step,diagonalShiftProgram,ready,hp,Nat.mul_comm]

theorem body_execute (s : MachineState) (hp : s.pc=8)
    (hg : s.indices 100100<s.indices 100000) :
    execute diagonalShiftProgram 7 s=some (bodyResult s) := by
  simp [execute,step,diagonalShiftProgram,bodyResult,hp,hg]

theorem finish_execute (s : MachineState) (hp : s.pc=8)
    (hg : ¬s.indices 100100<s.indices 100000) :
    execute diagonalShiftProgram 1 s=some {s with pc:=15} := by
  simp [execute,step,diagonalShiftProgram,hp,hg]

theorem shift_halted (s : MachineState) (hp : s.pc=15) : Halted diagonalShiftProgram s := by
  simp [Halted,diagonalShiftProgram,hp]

theorem stepProgram_correct (s : MachineState) (hp : s.pc=0) (hn : 0 < s.indices 100000) :
    execute stepProgram 4 s=some (stepResult s) ∧ Halted stepProgram (stepResult s) ∧
      (stepResult s).pc=4 ∧
      (stepResult s).registers 190=s.registers 90000/(8*(s.indices 100000:ℝ)) ∧
      (stepResult s).memory=s.memory ∧ (stepResult s).indices=s.indices ∧
      (∀ i,191 ≤ i → (stepResult s).registers i=s.registers i) := by
  have hnr : 0 < (s.indices 100000:ℝ) := by exact_mod_cast hn
  have hd : (s.indices 100000:ℝ)*8 ≠ 0 := by positivity
  refine ⟨?_,rfl,rfl,?_,rfl,rfl,?_⟩
  · simp [execute,step,stepProgram,stepResult,hp,hd]
  · simp [stepResult,mul_comm]
  · intro i hi
    simp [stepResult,Function.update_of_ne (by omega : i≠180),
      Function.update_of_ne (by omega : i≠181),Function.update_of_ne (by omega : i≠182),
      Function.update_of_ne (by omega : i≠190)]

end NLASeedTriangularJitterProgram
end
