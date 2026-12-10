module

/- Actual fixed-divisor Nat quotient/remainder by ordinary index instructions.
Its linear bound is sufficient for linear/quadratic recursion-node overhead. -/
public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLAFixedNaturalQuotient

open DeterministicSpectralRegularisation

def quotientProgram (q : ℕ) : Program := [
  .indexLiteral 66 0 1,
  .indexLiteral 67 q 2,
  .indexLiteral 68 1 3,
  .indexAdd 69 64 66 4,
  .indexBranchLT 69 67 7 5,
  .indexSub 69 69 67 6,
  .indexAdd 66 66 68 4,
  .halt]

theorem quotientProgram_length (q : ℕ) : (quotientProgram q).length = 8 := rfl

def quotientRound (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update s.indices 69 (s.indices 69 - s.indices 67))
      66 (s.indices 66 + 1)}

def quotientOutcome (s : MachineState) (counter remainder : ℕ) : MachineState :=
  {s with
    pc := 7
    indices := Function.update (Function.update s.indices 69 remainder) 66 counter}

theorem quotientRound_execute (q : ℕ) (s : MachineState) (hpc : s.pc = 4)
    (hDivisor : s.indices 67 = q) (hOne : s.indices 68 = 1) (hRemaining : q ≤ s.indices 69) :
    execute (quotientProgram q) 3 s = some (quotientRound s) := by
  simp [execute, step, quotientProgram, quotientRound, hpc, hDivisor, hOne,
    show ¬ s.indices 69 < q by omega]

theorem quotientOutcome_round (s : MachineState) (d r : ℕ) :
    quotientOutcome (quotientRound s) ((quotientRound s).indices 66 + d) r =
      quotientOutcome s (s.indices 66 + (d + 1)) r := by
  simp only [quotientOutcome, quotientRound]
  congr 1
  funext i
  by_cases h66 : i = 66 <;> by_cases h69 : i = 69 <;>
    simp_all [Function.update_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem quotient_loop (q d r : ℕ) (hq : 0 < q) (hr : r < q) (s : MachineState)
    (hpc : s.pc = 4) (hDivisor : s.indices 67 = q) (hOne : s.indices 68 = 1)
    (hRemaining : s.indices 69 = q * d + r) :
    execute (quotientProgram q) (3 * d + 1) s =
      some (quotientOutcome s (s.indices 66 + d) r) := by
  induction d generalizing s with
  | zero =>
    have hR : s.indices 69 = r := by simpa using hRemaining
    have hI : Function.update (Function.update s.indices 69 r) 66 (s.indices 66) = s.indices := by
      rw [← hR, Function.update_eq_self, Function.update_eq_self]
    simp [execute, step, quotientProgram, hpc, hDivisor, hR, hr, quotientOutcome, hI]
  | succ d ih =>
    have hBig : q ≤ s.indices 69 := by rw [hRemaining]; nlinarith
    have hRound := quotientRound_execute q s hpc hDivisor hOne hBig
    have hRem : (quotientRound s).indices 69 = q * d + r := by
      simp only [quotientRound, Function.update_of_ne (by decide : (69 : ℕ) ≠ 66), Function.update_self]
      rw [hRemaining, hDivisor, show q * (d + 1) + r = (q * d + r) + q by ring,
        Nat.add_sub_cancel]
    have hTail := ih (quotientRound s) rfl (by simpa [quotientRound] using hDivisor)
      (by simpa [quotientRound] using hOne) hRem
    rw [show 3 * (d + 1) + 1 = 3 + (3 * d + 1) by omega,
      execute_add, hRound, Option.bind_some, hTail, quotientOutcome_round]

def preparedQuotient (q : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update (Function.update s.indices
      66 0) 67 q) 68 1) 69 (s.indices 64)}

theorem preparedQuotient_execute (q : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (quotientProgram q) 4 s = some (preparedQuotient q s) := by
  simp [execute, step, quotientProgram, preparedQuotient, hpc]

/-- Quotient/remainder are proof-side specification values, never machine
inputs. Every setup, subtraction, counter update and guard is charged. -/
theorem quotientProgram_correct (q d r : ℕ) (hq : 0 < q) (hr : r < q)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 64 = q * d + r) :
    ∃ final, execute (quotientProgram q) (3 * d + 5) s = some final ∧
      Halted (quotientProgram q) final ∧ final.pc = 7 ∧ final.indices 66 = d ∧ final.indices 69 = r ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 66 → i ≠ 67 → i ≠ 68 → i ≠ 69 → final.indices i = s.indices i) := by
  let prepared := preparedQuotient q s
  let final := quotientOutcome prepared d r
  have hLoop := quotient_loop q d r hq hr prepared rfl (by simp [prepared, preparedQuotient])
    (by simp [prepared, preparedQuotient]) (by simpa [prepared, preparedQuotient] using hN)
  have hTrace : execute (quotientProgram q) (3 * d + 5) s = some final := by
    rw [show 3 * d + 5 = 4 + (3 * d + 1) by omega, execute_add,
      preparedQuotient_execute q s hpc, Option.bind_some, hLoop]
    simp [prepared, preparedQuotient, final]
  refine ⟨final, hTrace, rfl, rfl, ?_, ?_, rfl, rfl, ?_⟩
  · simp [final, quotientOutcome]
  · simp [final, quotientOutcome]
  · intro i h66 h67 h68 h69
    simp [final, quotientOutcome, prepared, preparedQuotient,
      Function.update_of_ne h66, Function.update_of_ne h67,
      Function.update_of_ne h68, Function.update_of_ne h69]

theorem quotientProgram_div_mod (q : ℕ) (hq : 0 < q) (s : MachineState) (hpc : s.pc = 0) :
    ∃ steps final, execute (quotientProgram q) steps s = some final ∧
      Halted (quotientProgram q) final ∧ final.pc = 7 ∧
      final.indices 66 = s.indices 64 / q ∧ final.indices 69 = s.indices 64 % q ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 66 → i ≠ 67 → i ≠ 68 → i ≠ 69 → final.indices i = s.indices i) ∧
      steps = 3 * (s.indices 64 / q) + 5 ∧ steps ≤ 3 * s.indices 64 + 5 := by
  obtain ⟨final, he, hh, hp, hd, hr, hm, hv, hi⟩ :=
    quotientProgram_correct q (s.indices 64 / q) (s.indices 64 % q) hq (Nat.mod_lt _ hq) s hpc
      (by nlinarith [Nat.mod_add_div (s.indices 64) q])
  exact ⟨3 * (s.indices 64 / q) + 5, final, he, hh, hp, hd, hr, hm, hv, hi, rfl,
    by have h := Nat.div_le_self (s.indices 64) q; omega⟩

/-- The fixed radix division at a recursion node has no divisibility or
    quotient certificate among its machine inputs. -/
theorem quotientProgram_power (q level : ℕ) (hq : 0 < q)
    (s : MachineState) (hpc : s.pc = 0) (hN : s.indices 64 = q ^ (level + 1)) :
    ∃ final, execute (quotientProgram q) (3 * q ^ level + 5) s = some final ∧
      Halted (quotientProgram q) final ∧ final.pc = 7 ∧
      final.indices 66 = q ^ level ∧ final.indices 69 = 0 ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 66 → i ≠ 67 → i ≠ 68 → i ≠ 69 → final.indices i = s.indices i) := by
  exact quotientProgram_correct q (q ^ level) 0 hq hq s hpc
    (by simpa only [pow_succ, Nat.mul_comm, Nat.add_zero] using hN)

theorem quotientProgram_in_caller (before after : Program) (stop : Instruction)
    (q : ℕ) (hq : 0 < q) (s : MachineState) (hpc : s.pc = before.length) :
    ∃ steps final, execute (embedProgram before (quotientProgram q) after stop) steps s = some final ∧
      (embedProgram before (quotientProgram q) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 7 ∧
      final.indices 66 = s.indices 64 / q ∧ final.indices 69 = s.indices 64 % q ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, i ≠ 66 → i ≠ 67 → i ≠ 68 → i ≠ 69 → final.indices i = s.indices i) ∧
      steps ≤ 3 * s.indices 64 + 5 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hd, hr, hm, hv, hi, _, ht⟩ :=
    quotientProgram_div_mod q hq source rfl
  have hStart : relocateState before.length source = s := by
    cases s
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hd, hr, hm, hv, hi, ht⟩
  · have h := embedProgram_execute before (quotientProgram q) after stop steps source final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before (quotientProgram q) after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAFixedNaturalQuotient
