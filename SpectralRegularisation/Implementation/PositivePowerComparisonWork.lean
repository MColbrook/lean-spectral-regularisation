module

public import SpectralRegularisation.Implementation.ScalarIntegerPowerWork

@[expose] public section

noncomputable section

namespace NLAPositivePowerComparison

open DeterministicSpectralRegularisation NLAScalarIntegerPower

def comparePrefix : Program := [.copy 0 11 1, .copy 5 12 2]

def compareAfter : Program := [.literal 6 0 26, .literal 6 1 26, .halt]

/-- Input exponent word11, base12, threshold10. Output6 is one iff base^p
    is at least the threshold. All powers are executed by the checked kernel. -/
def compareProgram : Program :=
  embedProgram comparePrefix powerProgram compareAfter (.branchLT 4 10 24 25)

theorem compareProgram_length : compareProgram.length = 27 := by decide

def compareReady (s : MachineState) : MachineState :=
  {s with
    pc := 2
    registers := Function.update (Function.update s.registers 0 (s.registers 11)) 5 (s.registers 12)}

theorem compareReady_execute (s : MachineState) (hpc : s.pc = 0) :
    execute compareProgram 2 s = some (compareReady s) := by
  simp [execute,step,compareProgram,comparePrefix,embedProgram,hpc,compareReady]

def compareFinished (s : MachineState) : MachineState :=
  {s with
    pc := 26
    registers := Function.update s.registers 6 (if s.registers 4 < s.registers 10 then 0 else 1)}

theorem compareFinished_execute (s : MachineState) (hpc : s.pc = 23) :
    execute compareProgram 2 s = some (compareFinished s) := by
  by_cases h : s.registers 4 < s.registers 10 <;>
    simp [execute,step,compareProgram,comparePrefix,compareAfter,powerProgram,
      embedProgram,relocateInstruction,hpc,compareFinished,h]

/-- No power, comparison flag, or trace is an input. Exponent0 and arbitrary
    real bases/thresholds are included; root clients later impose positivity. -/
theorem compareProgram_correct (p : ℕ) (initial : MachineState) (hpc : initial.pc = 0)
    (hP : initial.registers 11 = (p : ℝ)) :
    ∃ steps final, execute compareProgram steps initial = some final ∧ Halted compareProgram final ∧
      final.pc = 26 ∧ final.registers 4 = initial.registers 12 ^ p ∧
      final.registers 6 = (if initial.registers 12 ^ p < initial.registers 10 then 0 else 1) ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 7 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 13*Nat.clog 2 (p+1)+14 := by
  obtain ⟨t,powered,he,hStop,hPc,ht,hPower,hQ,hFuel,hR0,hR1,hMemory,hIndices,hRegisters⟩ :=
    powerProgram_in_caller comparePrefix compareAfter (.branchLT 4 10 24 25) p (compareReady initial)
      rfl (by simpa [compareReady] using hP)
  change execute compareProgram t (compareReady initial) = some powered at he
  have hPc23 : powered.pc = 23 := by simpa [comparePrefix] using hPc
  have hPower' : powered.registers 4 = initial.registers 12 ^ p := by
    simpa [compareReady] using hPower
  have hThreshold : powered.registers 10 = initial.registers 10 := by
    simpa [compareReady] using hRegisters 10 (by omega)
  have hFinish := compareFinished_execute powered hPc23
  have hTrace : execute compareProgram (2+t+2) initial = some (compareFinished powered) := by
    rw [execute_add,execute_add,compareReady_execute initial hpc,Option.bind_some,he,Option.bind_some]
    exact hFinish
  refine ⟨2+t+2,compareFinished powered,hTrace,?_,rfl,?_,?_,hMemory,?_,?_,by omega⟩
  · simp [Halted,compareFinished,compareProgram,comparePrefix,compareAfter,powerProgram,
      embedProgram,relocateInstruction]
  · simpa [compareFinished] using hPower'
  · simp [compareFinished,hPower',hThreshold]
  · exact hIndices
  · intro i hi
    change Function.update powered.registers 6 _ i = initial.registers i
    rw [Function.update_of_ne (by omega : i ≠ 6),hRegisters i (by omega)]
    simp [compareReady,Function.update_of_ne (by omega : i ≠ 0),
      Function.update_of_ne (by omega : i ≠ 5)]

theorem comparison_flag_iff (x A : ℝ) (p : ℕ) :
    (if x^p < A then (0 : ℝ) else 1) = 1 ↔ A ≤ x^p := by
  split_ifs with h <;> simp_all

theorem compareProgram_in_caller (before after : Program) (stop : Instruction)
    (p : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hP : initial.registers 11 = (p : ℝ)) :
    ∃ steps final, execute (embedProgram before compareProgram after stop) steps initial = some final ∧
      (embedProgram before compareProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+26 ∧ final.registers 4 = initial.registers 12 ^ p ∧
      final.registers 6 = (if initial.registers 12 ^ p < initial.registers 10 then 0 else 1) ∧
      final.memory = initial.memory ∧
      (∀ i, 5 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 7 ≤ i → final.registers i = initial.registers i) ∧
      steps ≤ 13*Nat.clog 2 (p+1)+14 := by
  let source : MachineState := {initial with pc := 0}
  obtain ⟨steps,result,he,hh,hp,hPower,hFlag,hm,hi,hr,ht⟩ :=
    compareProgram_correct p source rfl hP
  have hSource : relocateState before.length source = initial := by
    cases initial
    simp_all only [source,relocateState,Nat.add_zero]
  refine ⟨steps,relocateState before.length result,?_,?_,?_,hPower,hFlag,hm,hi,hr,ht⟩
  · have h := embedProgram_execute before compareProgram after stop steps source result he
    rw [hSource] at h
    exact h
  · exact embedProgram_halt_target before compareProgram after stop result hh
  · change before.length+result.pc = _
    rw [hp]

end NLAPositivePowerComparison

end
