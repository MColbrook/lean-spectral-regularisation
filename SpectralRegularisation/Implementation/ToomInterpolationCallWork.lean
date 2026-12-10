module

/- One actual rational-weighted shifted interpolation call. Fixed indices and
weights are code constants; variable coefficient counts use the AXPY loop. -/
public import SpectralRegularisation.Implementation.ToomShiftedAccumulateWork
public import SpectralRegularisation.Implementation.ToomRationalWeightsWork

@[expose] public section

noncomputable section

namespace NLAToomInterpolationCall

open DeterministicSpectralRegularisation NLAToomWeightedAccumulate
open NLAToomShiftedAccumulate NLAToomRationalWeights NLAFixedArityToom Polynomial

def interpolationSetup {N : ℕ} (i j : Fin N) : Program := [
  .literal 8 (rationalWeight i j) 1,
  .literal 9 0 2,
  .indexLiteral 25 j.val 3,
  .indexMul 16 33 25 4,
  .indexAdd 16 34 16 5,
  .indexLiteral 25 i.val 6,
  .indexMul 17 35 25 7,
  .indexAdd 17 36 17 8,
  .indexLiteral 28 0 9,
  .indexAdd 0 37 28 10]

def interpolationCallCode {N : ℕ} (i j : Fin N) (start : ℕ) : Program :=
  (interpolationSetup i j).map (relocateInstruction start .halt) ++
    accumulateProgram.map (relocateInstruction (start + 10) (.indexLiteral 28 0 (start + 37)))

theorem interpolationSetup_length {N : ℕ} (i j : Fin N) : (interpolationSetup i j).length = 10 := rfl

theorem interpolationCallCode_length {N : ℕ} (i j : Fin N) (start : ℕ) :
    (interpolationCallCode i j start).length = 37 := by
  simp [interpolationCallCode, interpolationSetup_length, accumulateProgram_length]

def preparedInterpolation {N : ℕ} (i j : Fin N) (s : MachineState) : MachineState :=
  {s with
    pc := 10
    registers := Function.update (Function.update s.registers 8 (rationalWeight i j : ℝ)) 9 0
    indices := Function.update (Function.update (Function.update (Function.update (Function.update s.indices
      25 i.val) 16 (s.indices 34 + s.indices 33 * j.val))
      17 (s.indices 36 + s.indices 35 * i.val)) 28 0) 0 (s.indices 37)}

theorem interpolationSetup_execute {N : ℕ} (i j : Fin N) (s : MachineState) (hpc : s.pc = 0) :
    execute (interpolationSetup i j) 10 s = some (preparedInterpolation i j s) := by
  simp [execute, step, interpolationSetup, preparedInterpolation, hpc]
  funext r
  by_cases h0 : r = 0 <;> by_cases h16 : r = 16 <;> by_cases h17 : r = 17 <;>
    by_cases h25 : r = 25 <;> by_cases h28 : r = 28 <;> simp_all [Function.update_apply]

def interpolationResult (start : ℕ) (s : MachineState) : MachineState :=
  {s with pc := start + 37, indices := Function.update s.indices 28 0}

/-- Exact caller trace with the interpolation weight supplied by code, not by
input memory or an assumed scalar oracle. -/
theorem interpolationCall_correct {N : ℕ} (i j : Fin N) (before after : Program)
    (p q : Polynomial ℂ) (M C d products output : ℕ) (s : MachineState)
    (hpc : s.pc = before.length) (hProductStride : s.indices 33 = 2 * C)
    (hProducts : s.indices 34 = products) (hShiftStride : s.indices 35 = 2 * d)
    (hOutput : s.indices 36 = output) (hCount : s.indices 37 = C)
    (hFits : d * i.val + C ≤ M) (hDegree : q.degree < C)
    (hInputWords : ∀ t < C, complexWord s.memory (products + 2 * C * j.val) t = q.coeff t)
    (hOutputWords : ∀ t < M, complexWord s.memory output t = p.coeff t)
    (hSeparate : output + 2 * M ≤ products ∨ products + 2 * C * N ≤ output) :
    ∃ steps final, execute (before ++ interpolationCallCode i j before.length ++ after) steps s = some final ∧
      final.pc = before.length + 37 ∧
      (∀ t < M, complexWord final.memory output t =
        (p + interpolationWeight integerNode i j • (X ^ (d * i.val) * q)).coeff t) ∧
      (∀ address, address < output + 2 * (d * i.val) ∨
        output + 2 * (d * i.val) + 2 * C ≤ address → final.memory address = s.memory address) ∧
      (∀ r, 29 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 22 * C + 16 := by
  let full := before ++ interpolationCallCode i j before.length ++ after
  let initial : MachineState := {s with pc := 0}
  let prepared := relocateState before.length (preparedInterpolation i j initial)
  let extendedBefore := before ++ (interpolationSetup i j).map (relocateInstruction before.length .halt)
  let stop : Instruction := .indexLiteral 28 0 (before.length + 37)
  have hInitial : relocateState before.length initial = s := by
    cases s
    simp_all only [initial, relocateState, Nat.add_zero]
  have hSetup : execute full 10 s = some prepared := by
    have h := embedProgram_execute before (interpolationSetup i j)
      (accumulateProgram.map (relocateInstruction (before.length + 10) stop) ++ after) .halt
      10 initial (preparedInterpolation i j initial) (interpolationSetup_execute i j initial rfl)
    rw [hInitial] at h
    simpa only [full, interpolationCallCode, embedProgram, List.append_assoc, prepared, stop] using h
  have hExtended : extendedBefore.length = before.length + 10 := by
    simp [extendedBefore, interpolationSetup_length]
  have hFull : embedProgram extendedBefore accumulateProgram after stop = full := by
    simp [embedProgram, full, interpolationCallCode, extendedBefore, interpolationSetup_length, List.append_assoc, stop]
  have hSeparateRow : output + 2 * M ≤ products + 2 * C * j.val ∨
      products + 2 * C * j.val + 2 * C ≤ output := by
    have hJ : 2 * C * j.val + 2 * C ≤ 2 * C * N := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 * C) (Nat.succ_le_of_lt j.isLt)
    rcases hSeparate with h | h <;> omega
  obtain ⟨steps, final, he, hstop, hp, hw, hf, hn, hi, hr, ht⟩ :=
    shifted_accumulate_in_caller extendedBefore after stop p q (interpolationWeight integerNode i j)
      M C (d * i.val) (products + 2 * C * j.val) output prepared
      (by simp [prepared, preparedInterpolation, relocateState, hExtended])
      (by simp [prepared, preparedInterpolation, relocateState, initial, hCount])
      (by simp [prepared, preparedInterpolation, relocateState, initial, hProducts, hProductStride])
      (by simp [prepared, preparedInterpolation, relocateState, initial, hOutput, hShiftStride, Nat.mul_assoc])
      (by
        have h := rationalWeight_cast i j
        apply Complex.ext
        · simpa [inputValue, prepared, preparedInterpolation, relocateState, initial] using congrArg Complex.re h
        · simpa [inputValue, prepared, preparedInterpolation, relocateState, initial] using congrArg Complex.im h)
      hFits hDegree hInputWords hOutputWords hSeparateRow
  rw [hFull] at he hstop
  have hLast : execute full 1 final = some (interpolationResult before.length final) := by
    simp [execute, step, hstop, stop, interpolationResult]
  have hTrace : execute full (10 + steps + 1) s = some (interpolationResult before.length final) := by
    rw [execute_add, execute_add, hSetup, Option.bind_some, he, Option.bind_some]
    exact hLast
  refine ⟨10 + steps + 1, interpolationResult before.length final, hTrace, rfl, hw, hf, ?_, ?_, by omega⟩
  · intro r hR
    rw [show (interpolationResult before.length final).indices r = final.indices r by
      simp [interpolationResult, Function.update_of_ne (by omega : r ≠ 28)], hi r (by omega)]
    simp [prepared, preparedInterpolation, relocateState, initial, Function.update_of_ne (by omega : r ≠ 0),
      Function.update_of_ne (by omega : r ≠ 16), Function.update_of_ne (by omega : r ≠ 17),
      Function.update_of_ne (by omega : r ≠ 25), Function.update_of_ne (by omega : r ≠ 28)]
  · intro r hR
    change final.registers r = s.registers r
    rw [hr r (by omega)]
    simp [prepared, preparedInterpolation, relocateState, initial,
      Function.update_of_ne (by omega : r ≠ 8), Function.update_of_ne (by omega : r ≠ 9)]

end NLAToomInterpolationCall
