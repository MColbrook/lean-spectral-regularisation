module

public import SpectralRegularisation
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! Shared actual natural ceil-log-two kernel. Only natural literals,
comparisons, additions and multiplication are executed. -/

noncomputable section

namespace NLANaturalCeilLog

open DeterministicSpectralRegularisation

def ceilLogProgram : Program := [
  .indexLiteral 100 0 1,
  .indexLiteral 103 1 2,
  .indexLiteral 102 1 3,
  .indexLiteral 104 2 4,
  .indexBranchLT 103 105 5 7,
  .indexMul 103 103 104 6,
  .indexAdd 100 100 102 4,
  .halt]

theorem ceilLogProgram_length : ceilLogProgram.length = 8 := by decide

def readyState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 100 0
  let ix := Function.update ix 103 1
  let ix := Function.update ix 102 1
  {s with pc := 4, indices := Function.update ix 104 2}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute ceilLogProgram 4 s = some (readyState s) := by
  simp [execute, step, ceilLogProgram, hpc, readyState]

def roundState (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 103 (2*s.indices 103)
  {s with pc := 4, indices := Function.update ix 100 (s.indices 100+1)}

theorem round_execute (s : MachineState) (hpc : s.pc = 4)
    (hOne : s.indices 102 = 1) (hTwo : s.indices 104 = 2)
    (hLess : s.indices 103 < s.indices 105) :
    execute ceilLogProgram 3 s = some (roundState s) := by
  simp [execute, step, ceilLogProgram, hpc, hOne, hTwo, hLess, roundState, Nat.mul_comm 2]

theorem finish_execute (s : MachineState) (hpc : s.pc = 4)
    (hLess : ¬ s.indices 103 < s.indices 105) :
    execute ceilLogProgram 1 s = some {s with pc := 7} := by
  simp [execute, step, ceilLogProgram, hpc, hLess]

theorem power_lt_before_clog (Q j : ℕ) (hj : j < Nat.clog 2 Q) : (2:ℕ)^j < Q := by
  have hQ : 1 < Q := by
    by_contra h
    have hc := Nat.clog_of_right_le_one (by omega : Q ≤ 1) 2
    omega
  have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hQ
  have hPositive : 0 < Nat.clog 2 Q := by omega
  have hSucc := Nat.succ_pred_eq_of_pos hPositive
  exact (Nat.pow_le_pow_right (by decide : 1 ≤ (2:ℕ)) (by omega : j ≤ (Nat.clog 2 Q).pred)).trans_lt hPred

theorem clog_le_of_le_power (Q k : ℕ) (hQ : Q ≤ 2^k) : Nat.clog 2 Q ≤ k := by
  by_contra h
  have hLt := power_lt_before_clog Q k (by omega)
  omega

theorem loop_from_stage (Q : ℕ) :
    ∀ remaining j, j+remaining = Nat.clog 2 Q → ∀ s : MachineState,
      s.pc = 4 → s.indices 102 = 1 → s.indices 104 = 2 → s.indices 105 = Q →
      s.indices 100 = j → s.indices 103 = 2^j →
      ∃ final, execute ceilLogProgram (3*remaining+1) s = some final ∧
        final.pc = 7 ∧ final.indices 100 = Nat.clog 2 Q ∧ final.indices 103 = 2^(Nat.clog 2 Q) ∧
        final.memory = s.memory ∧ final.registers = s.registers ∧
        (∀ i, i ≠ 100 → i ≠ 103 → final.indices i = s.indices i) := by
  intro remaining
  induction remaining with
  | zero =>
    intro j hj s hpc hOne hTwo hQ hK hP
    have hjK : j = Nat.clog 2 Q := by omega
    have hK' : s.indices 100 = Nat.clog 2 Q := hK.trans hjK
    have hP' : s.indices 103 = 2^(Nat.clog 2 Q) := hP.trans (congrArg (fun k : ℕ => (2:ℕ)^k) hjK)
    have hNot : ¬ s.indices 103 < s.indices 105 := by
      rw [hP', hQ]
      exact not_lt.mpr (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) Q)
    exact ⟨{s with pc := 7}, finish_execute s hpc hNot, rfl, hK', hP', rfl, rfl, fun _ _ _ => rfl⟩
  | succ remaining ih =>
    intro j hj s hpc hOne hTwo hQ hK hP
    have hLess : s.indices 103 < s.indices 105 := by
      rw [hP, hQ]
      exact power_lt_before_clog Q j (by omega)
    have hRound := round_execute s hpc hOne hTwo hLess
    obtain ⟨final, hRun, hPc, hKf, hPf, hMem, hReg, hIx⟩ :=
      ih (j+1) (by omega) (roundState s) rfl
        (by simpa [roundState] using hOne) (by simpa [roundState] using hTwo)
        (by simpa [roundState] using hQ) (by simp [roundState, hK])
        (by simp [roundState, hP, pow_succ, Nat.mul_comm 2])
    have hAll := NLAScalarTrialSelector.execute_trans _ 3 (3*remaining+1) s (roundState s) final hRound hRun
    refine ⟨final, ?_, hPc, hKf, hPf, hMem, hReg, ?_⟩
    · simpa only [show 3*(remaining+1)+1 = 3+(3*remaining+1) by omega] using hAll
    · intro i hiK hiP
      simpa [roundState, Function.update_of_ne hiK, Function.update_of_ne hiP] using hIx i hiK hiP

/-- The exact requested eight-entry program, including Q=0 and Q=1.
The power is positive and least; the returned exponent is actually stored.
Every guard, update and setup instruction is charged. -/
theorem ceilLogProgram_correct (Q : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hQ : initial.indices 105 = Q) :
    ∃ final, execute ceilLogProgram (3*Nat.clog 2 Q+5) initial = some final ∧
      Halted ceilLogProgram final ∧ final.pc = 7 ∧
      final.indices 100 = Nat.clog 2 Q ∧ final.indices 103 = 2^(final.indices 100) ∧
      Q ≤ final.indices 103 ∧ 0 < final.indices 103 ∧ final.indices 103 < 2*max 1 Q ∧
      (∀ k : ℕ, Q ≤ 2^k → final.indices 100 ≤ k ∧ final.indices 103 ≤ 2^k) ∧
      final.indices 105 = Q ∧ final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, i ≠ 100 → i ≠ 102 → i ≠ 103 → i ≠ 104 → final.indices i = initial.indices i) := by
  have hSetup := setup_execute initial hpc
  obtain ⟨final, hRun, hPc, hK, hP, hMem, hReg, hIx⟩ :=
    loop_from_stage Q (Nat.clog 2 Q) 0 (by omega) (readyState initial) rfl
      (by simp [readyState]) (by simp [readyState]) (by simpa [readyState] using hQ)
      (by simp [readyState]) (by simp [readyState])
  have hAll := NLAScalarTrialSelector.execute_trans _ 4 (3*Nat.clog 2 Q+1) initial (readyState initial) final hSetup hRun
  refine ⟨final, ?_, ?_, hPc, hK, by rw [hK]; exact hP,
    ?_, ?_, ?_, ?_, ?_, hMem, hReg, ?_⟩
  · simpa only [show 3*Nat.clog 2 Q+5 = 4+(3*Nat.clog 2 Q+1) by omega] using hAll
  · simp [Halted, hPc, ceilLogProgram]
  · rw [hP]; exact Nat.le_pow_clog (by decide : 1 < (2:ℕ)) Q
  · rw [hP]; positivity
  · rw [hP]
    by_cases hSmall : Q ≤ 1
    · rw [Nat.clog_of_right_le_one hSmall 2, pow_zero]
      omega
    · have hLarge : 1 < Q := by omega
      have hPred := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hLarge
      have hPositive := Nat.clog_pos (by decide : 1 < (2:ℕ)) hLarge
      have hSucc : Nat.clog 2 Q = (Nat.clog 2 Q).pred+1 := (Nat.succ_pred_eq_of_pos hPositive).symm
      rw [hSucc, pow_succ, Nat.max_eq_right (by omega : 1 ≤ Q)]
      omega
  · intro k hk
    have hLeast := clog_le_of_le_power Q k hk
    exact ⟨by simpa [hK] using hLeast, by rw [hP]; exact Nat.pow_le_pow_right (by decide) hLeast⟩
  · exact (hIx 105 (by decide) (by decide)).trans (by simpa [readyState] using hQ)
  · intro i h100 h102 h103 h104
    simpa [readyState, Function.update_of_ne h100, Function.update_of_ne h102,
      Function.update_of_ne h103, Function.update_of_ne h104] using hIx i h100 h103

theorem ceilLogProgram_in_caller (before after : Program) (stop : Instruction)
    (Q : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hQ : initial.indices 105 = Q) :
    ∃ final, execute (embedProgram before ceilLogProgram after stop) (3*Nat.clog 2 Q+5) initial = some final ∧
      (embedProgram before ceilLogProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+7 ∧ final.indices 100 = Nat.clog 2 Q ∧
      final.indices 103 = 2^(final.indices 100) ∧ Q ≤ final.indices 103 ∧
      0 < final.indices 103 ∧ final.indices 103 < 2*max 1 Q ∧
      (∀ k : ℕ, Q ≤ 2^k → final.indices 100 ≤ k ∧ final.indices 103 ≤ 2^k) ∧
      final.indices 105 = Q ∧ final.memory = initial.memory ∧ final.registers = initial.registers ∧
      (∀ i, i ≠ 100 → i ≠ 102 → i ≠ 103 → i ≠ 104 → final.indices i = initial.indices i) := by
  obtain ⟨final, hRun, hHalt, hPc, hK, hP, hBound, hPos, hUpper, hLeast, hInput, hMem, hReg, hIx⟩ :=
    ceilLogProgram_correct Q {initial with pc := 0} rfl hQ
  have hStart : relocateState before.length {initial with pc := 0} = initial := by
    change {initial with pc := before.length+0} = initial
    rw [Nat.add_zero, ← hpc]
  have hAll := embedProgram_execute before ceilLogProgram after stop (3*Nat.clog 2 Q+5)
    {initial with pc := 0} final hRun
  rw [hStart] at hAll
  exact ⟨relocateState before.length final, hAll,
    embedProgram_halt_target before ceilLogProgram after stop final hHalt,
    congrArg (before.length+·) hPc, hK, hP, hBound, hPos, hUpper, hLeast, hInput, hMem, hReg, hIx⟩

/-- The root-grid input has a uniformly bounded returned depth, with m=0
also valid. This is an inequality about the actual stored ceil-log output. -/
theorem root_grid_depth_bound (m : ℕ) :
    Nat.clog 2 (2^37*m^2) ≤ 37+2*Nat.clog 2 m := by
  apply clog_le_of_le_power
  have hm : m ≤ 2^(Nat.clog 2 m) := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) m
  calc
    2^37*m^2 ≤ 2^37*(2^(Nat.clog 2 m))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 2)
    _ = 2^(37+2*Nat.clog 2 m) := by
      simp only [pow_add, Nat.mul_comm 2 (Nat.clog 2 m), pow_mul]

end NLANaturalCeilLog

end
