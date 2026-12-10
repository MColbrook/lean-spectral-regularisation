module

public import SpectralRegularisation
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! A charged natural-index square capacity loop.  The proof organization is
adapted from lemma_scope's frozen `NaturalCeilLogWork`; the new seven-entry
program computes a side length by comparing its actual square with the input.
No square-root or real-to-index instruction is used. -/

noncomputable section
namespace NLABrentKungCapacity
open DeterministicSpectralRegularisation

def capacityProgram : Program := [
  .indexLiteral 100 1 1,
  .indexLiteral 101 2 2,
  .indexMul 102 100 100 3,
  .indexBranchLT 102 105 4 6,
  .indexMul 100 100 101 5,
  .copy 0 0 2,
  .halt]

theorem capacityProgram_length : capacityProgram.length = 7 := by decide

def readyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 100 1
  {s with pc := 2, indices := Function.update ix 101 2}

def roundState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 102 (s.indices 100*s.indices 100)
  {s with pc := 2, indices := Function.update ix 100 (2*s.indices 100)}

def finishState (s : MachineState) : MachineState :=
  {s with pc := 6, indices := Function.update s.indices 102 (s.indices 100*s.indices 100)}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute capacityProgram 2 s = some (readyState s) := by
  simp [execute,step,capacityProgram,hpc,readyState]

theorem round_execute (s : MachineState) (hpc : s.pc = 2)
    (hTwo : s.indices 101 = 2) (hLess : s.indices 100*s.indices 100 < s.indices 105) :
    execute capacityProgram 4 s = some (roundState s) := by
  simp [execute,step,capacityProgram,hpc,hTwo,hLess,roundState,Nat.mul_comm 2]

theorem finish_execute (s : MachineState) (hpc : s.pc = 2)
    (hNot : ¬s.indices 100*s.indices 100 < s.indices 105) :
    execute capacityProgram 2 s = some (finishState s) := by
  simp [execute,step,capacityProgram,hpc,hNot,finishState]

theorem side_square (j : ℕ) : (2^j)*(2^j) = (4:ℕ)^j := by
  rw [←mul_pow]
  norm_num

theorem power_lt_before_clog (e j : ℕ) (hj : j < Nat.clog 4 e) : (4:ℕ)^j < e := by
  have hLarge : 1 < e := by
    by_contra h
    have hZero := Nat.clog_of_right_le_one (by omega : e ≤ 1) 4
    omega
  have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < (4:ℕ)) hLarge
  have hPositive := Nat.clog_pos (by decide : 1 < (4:ℕ)) hLarge
  exact (Nat.pow_le_pow_right (by decide : 1 ≤ (4:ℕ))
    (Nat.le_pred_of_lt hj)).trans_lt hPred

theorem loop_from_stage (e : ℕ) :
    ∀ remaining j, j+remaining = Nat.clog 4 e → ∀ s : MachineState,
      s.pc = 2 → s.indices 101 = 2 → s.indices 105 = e → s.indices 100 = 2^j →
      ∃ final, execute capacityProgram (4*remaining+2) s = some final ∧
        final.pc = 6 ∧ final.indices 100 = 2^(Nat.clog 4 e) ∧
        final.indices 102 = final.indices 100*final.indices 100 ∧
        final.memory = s.memory ∧ final.registers = s.registers ∧
        (∀ i, i ≠ 100 → i ≠ 102 → final.indices i = s.indices i) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hTwo hE hSide
    have hjD : j = Nat.clog 4 e := by omega
    have hSide' : s.indices 100 = 2^(Nat.clog 4 e) := hSide.trans (congrArg (2^·) hjD)
    have hNot : ¬s.indices 100*s.indices 100 < s.indices 105 := by
      rw [hSide',hE,side_square]
      exact not_lt.mpr (Nat.le_pow_clog (by decide : 1 < (4:ℕ)) e)
    refine ⟨finishState s,finish_execute s hpc hNot,rfl,?_,?_,rfl,rfl,?_⟩
    · simpa [finishState] using hSide'
    · simp [finishState]
    · intro i h100 h102
      simp [finishState,Function.update_of_ne h102]
  | succ remaining ih =>
    intro j hj s hpc hTwo hE hSide
    have hLess : s.indices 100*s.indices 100 < s.indices 105 := by
      rw [hSide,hE,side_square]
      exact power_lt_before_clog e j (by omega)
    have hRound := round_execute s hpc hTwo hLess
    obtain ⟨final,hRun,hPc,hSideF,hSquare,hMemory,hRegisters,hIndices⟩ :=
      ih (j+1) (by omega) (roundState s) rfl
        (by simpa [roundState] using hTwo) (by simpa [roundState] using hE)
        (by simp [roundState,hSide,pow_succ,Nat.mul_comm 2])
    have hAll := NLAScalarTrialSelector.execute_trans _ 4 (4*remaining+2) s (roundState s) final hRound hRun
    refine ⟨final,?_,hPc,hSideF,hSquare,hMemory,hRegisters,?_⟩
    · simpa only [show 4*(remaining+1)+2 = 4+(4*remaining+2) by omega] using hAll
    · intro i h100 h102
      simpa [roundState,Function.update_of_ne h100,Function.update_of_ne h102] using hIndices i h100 h102

theorem capacityProgram_correct (e : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hE : initial.indices 105 = e) :
    ∃ final, execute capacityProgram (4*Nat.clog 4 e+4) initial = some final ∧
      Halted capacityProgram final ∧ final.pc = 6 ∧
      final.indices 100 = 2^(Nat.clog 4 e) ∧
      final.indices 102 = final.indices 100*final.indices 100 ∧
      e ≤ final.indices 102 ∧ 0 < final.indices 100 ∧ final.indices 102 < 4*max 1 e ∧
      final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, i ≠ 100 → i ≠ 101 → i ≠ 102 → final.indices i = initial.indices i) := by
  have hSetup := setup_execute initial hpc
  obtain ⟨final,hRun,hPc,hSide,hSquare,hMemory,hRegisters,hIndices⟩ :=
    loop_from_stage e (Nat.clog 4 e) 0 (by omega) (readyState initial) rfl
      (by simp [readyState]) (by simpa [readyState] using hE) (by simp [readyState])
  have hAll := NLAScalarTrialSelector.execute_trans _ 2 (4*Nat.clog 4 e+2) initial (readyState initial) final hSetup hRun
  have hPower : final.indices 102 = 4^(Nat.clog 4 e) := by rw [hSquare,hSide,side_square]
  refine ⟨final,?_,?_,hPc,hSide,hSquare,?_,?_,?_,hMemory,hRegisters,?_⟩
  · simpa only [show 4*Nat.clog 4 e+4 = 2+(4*Nat.clog 4 e+2) by omega] using hAll
  · simp [Halted,hPc,capacityProgram]
  · rw [hPower]
    exact Nat.le_pow_clog (by decide : 1 < (4:ℕ)) e
  · rw [hSide]
    positivity
  · rw [hPower]
    by_cases hSmall : e ≤ 1
    · rw [Nat.clog_of_right_le_one hSmall 4,pow_zero]
      omega
    · have hLarge : 1 < e := by omega
      have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < (4:ℕ)) hLarge
      have hPositive := Nat.clog_pos (by decide : 1 < (4:ℕ)) hLarge
      have hSucc : Nat.clog 4 e = (Nat.clog 4 e).pred+1 := (Nat.succ_pred_eq_of_pos hPositive).symm
      rw [hSucc,pow_succ,Nat.max_eq_right (by omega : 1 ≤ e)]
      omega
  · intro i h100 h101 h102
    simpa [readyState,Function.update_of_ne h100,Function.update_of_ne h101] using hIndices i h100 h102

theorem capacityProgram_in_caller (before after : Program) (stop : Instruction)
    (e : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hE : initial.indices 105 = e) :
    ∃ final, execute (embedProgram before capacityProgram after stop) (4*Nat.clog 4 e+4) initial = some final ∧
      (embedProgram before capacityProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+6 ∧ final.indices 100 = 2^(Nat.clog 4 e) ∧
      final.indices 102 = final.indices 100*final.indices 100 ∧
      e ≤ final.indices 102 ∧ 0 < final.indices 100 ∧ final.indices 102 < 4*max 1 e ∧
      final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, i ≠ 100 → i ≠ 101 → i ≠ 102 → final.indices i = initial.indices i) := by
  obtain ⟨final,hRun,hHalt,hPc,hSide,hSquare,hCover,hPositive,hUpper,hMemory,hRegisters,hIndices⟩ :=
    capacityProgram_correct e {initial with pc := 0} rfl hE
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero,←hpc]
  have hAll := embedProgram_execute before capacityProgram after stop (4*Nat.clog 4 e+4)
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final,hAll,
    embedProgram_halt_target before capacityProgram after stop final hHalt,
    congrArg (before.length+·) hPc,hSide,hSquare,hCover,hPositive,hUpper,hMemory,hRegisters,hIndices⟩

end NLABrentKungCapacity
