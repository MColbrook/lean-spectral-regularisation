module

/- Actual Toom interpolation with charged count/stride preparation and output
zeroing. Its inputs are only ordinary point-product arrays and their size. -/
public import SpectralRegularisation.Implementation.ToomInterpolationStageWork
public import SpectralRegularisation.Implementation.ZeroWordArrayWork

@[expose] public section

noncomputable section

namespace NLAToomInterpolationProgram

open DeterministicSpectralRegularisation NLAToomWeightedAccumulate NLAZeroWordArray
open NLAToomInterpolationStage NLAFixedArityToom Polynomial

def productCount (d : ℕ) : ℕ := 2 * d - 1
def outputCount (k d : ℕ) : ℕ := 2 * (k * d) - 1

def prepareProgram (k : ℕ) : Program := [
  .indexLiteral 25 2 1,
  .indexLiteral 26 1 2,
  .indexMul 37 12 25 3,
  .indexSub 37 37 26 4,
  .indexMul 33 37 25 5,
  .indexMul 35 12 25 6,
  .indexLiteral 27 k 7,
  .indexMul 0 12 27 8,
  .indexMul 0 0 25 9,
  .indexSub 0 0 26 10,
  .indexMul 0 0 25 11,
  .indexLiteral 28 0 12,
  .indexAdd 16 36 28 13]

theorem prepareProgram_length (k : ℕ) : (prepareProgram k).length = 13 := rfl

def preparedState (k : ℕ) (s : MachineState) : MachineState :=
  {s with
    pc := 13
    indices := Function.update (Function.update (Function.update (Function.update
      (Function.update (Function.update (Function.update (Function.update (Function.update s.indices
      25 2) 26 1) 37 (productCount (s.indices 12))) 33 (2 * productCount (s.indices 12)))
      35 (2 * s.indices 12)) 27 k) 0 (2 * outputCount k (s.indices 12))) 28 0) 16 (s.indices 36)}

theorem prepareProgram_execute (k : ℕ) (s : MachineState) (hpc : s.pc = 0) :
    execute (prepareProgram k) 13 s = some (preparedState k s) := by
  simp [execute, step, prepareProgram, preparedState, productCount, outputCount,
    hpc, Nat.mul_comm, Nat.mul_left_comm]

def interpolationPrefix (k : ℕ) : Program :=
  prepareProgram k ++ zeroProgram.map (relocateInstruction 13 (.copy 0 0 22))

def interpolationProgram (k : ℕ) : Program :=
  interpolationPrefix k ++ interpolationCode (allPairs (2 * k - 1)) 22 ++ [.halt]

theorem interpolationPrefix_length (k : ℕ) : (interpolationPrefix k).length = 22 := by
  simp [interpolationPrefix, prepareProgram_length, zeroProgram_length]

theorem interpolationProgram_length (k : ℕ) :
    (interpolationProgram k).length = 37 * ((2 * k - 1) * (2 * k - 1)) + 23 := by
  simp [interpolationProgram, interpolationPrefix_length, interpolationCode_length, allPairs_length]
  omega

theorem shifted_product_fits (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (i : Fin (2 * k - 1)) :
    d * i.val + productCount d ≤ outputCount k d := by
  have hi : i.val + 2 ≤ 2 * k := by have h := i.isLt; omega
  have hm := Nat.mul_le_mul_left d hi
  have hc : (2 * d - 1) + 1 = 2 * d := Nat.sub_add_cancel (by omega)
  have hn : (2 * (k * d) - 1) + 1 = 2 * (k * d) := Nat.sub_add_cancel (by nlinarith)
  dsimp [productCount, outputCount]
  nlinarith

theorem interpolationProgram_correct (k d products output : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (q : Fin (2 * k - 1) → Polynomial ℂ) (s : MachineState) (hpc : s.pc = 0)
    (hD : s.indices 12 = d) (hProducts : s.indices 34 = products) (hOutput : s.indices 36 = output)
    (hDegree : ∀ j, (q j).degree < productCount d)
    (hInput : ∀ j : Fin (2 * k - 1), ∀ t < productCount d,
      complexWord s.memory (products + 2 * productCount d * j.val) t = (q j).coeff t)
    (hSeparate : output + 2 * outputCount k d ≤ products ∨
      products + 2 * productCount d * (2 * k - 1) ≤ output) :
    ∃ steps final, execute (interpolationProgram k) steps s = some final ∧
      Halted (interpolationProgram k) final ∧
      final.pc = 22 + 37 * ((2 * k - 1) * (2 * k - 1)) ∧
      (∀ t < outputCount k d, complexWord final.memory output t = (combineProducts k d q).coeff t) ∧
      (∀ j : Fin (2 * k - 1), ∀ t < productCount d,
        complexWord final.memory (products + 2 * productCount d * j.val) t = (q j).coeff t) ∧
      (∀ address, address < output ∨ output + 2 * outputCount k d ≤ address →
        final.memory address = s.memory address) ∧
      (∀ r, 38 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ 8 * outputCount k d + 19 + ((2 * k - 1) * (2 * k - 1)) * (22 * productCount d + 16) := by
  let M := outputCount k d
  let C := productCount d
  let N := 2 * k - 1
  let after := interpolationCode (allPairs N) 22 ++ [.halt]
  let prepared := preparedState k s
  let full := interpolationProgram k
  have hPrepare : execute full 13 s = some prepared := by
    have h := embedProgram_execute [] (prepareProgram k)
      (zeroProgram.map (relocateInstruction 13 (.copy 0 0 22)) ++ after) .halt
      13 s prepared (prepareProgram_execute k s hpc)
    simpa [full, interpolationProgram, interpolationPrefix, after, N, embedProgram,
      prepareProgram, relocateInstruction, relocateState, prepared] using h
  have hAsZero : embedProgram (prepareProgram k) zeroProgram after (.copy 0 0 22) = full := by
    simp [embedProgram, full, interpolationProgram, interpolationPrefix, after, N, prepareProgram_length,
      List.append_assoc]
  obtain ⟨tz, zeroed, heZero, hStopZero, hpZero, hwZero, hfZero, hnZero, hiZero, hrZero, htZero⟩ :=
    zeroProgram_in_caller (prepareProgram k) after (.copy 0 0 22) (2 * M) output prepared
      rfl (by simp [prepared, preparedState, hD, M]) (by simp [prepared, preparedState, hOutput])
  rw [hAsZero] at heZero hStopZero
  let ready : MachineState := {zeroed with pc := 22}
  have hBridge : execute full 1 zeroed = some ready := by
    simp [execute, step, hStopZero, ready]
  have hInputs : ∀ j : Fin N, ∀ t < C,
      complexWord ready.memory (products + 2 * C * j.val) t = (q j).coeff t := by
    intro j t hT
    have hRow : 2 * C * j.val + 2 * C ≤ 2 * C * N := by
      simpa [Nat.mul_succ] using Nat.mul_le_mul_left (2 * C) (Nat.succ_le_of_lt j.isLt)
    have hRe := hfZero (products + 2 * C * j.val + 2 * t)
      (by change output + 2 * M ≤ products ∨ products + 2 * C * N ≤ output at hSeparate
          rcases hSeparate with h | h <;> omega)
    have hIm := hfZero (products + 2 * C * j.val + 2 * t + 1)
      (by change output + 2 * M ≤ products ∨ products + 2 * C * N ≤ output at hSeparate
          rcases hSeparate with h | h <;> omega)
    have hWord : complexWord ready.memory (products + 2 * C * j.val) t =
        complexWord s.memory (products + 2 * C * j.val) t := by
      apply Complex.ext <;> dsimp [complexWord, ready] <;> simpa [prepared, preparedState] using (by assumption)
    exact hWord.trans (hInput j t hT)
  have hZeros : ∀ t < M, complexWord ready.memory output t = (0 : Polynomial ℂ).coeff t := by
    intro t hT
    have hRe := hwZero (2 * t) (by omega)
    have hIm := hwZero (2 * t + 1) (by omega)
    apply Complex.ext <;> simp [complexWord, ready, hRe, hIm, Nat.add_assoc]
  obtain ⟨ti, final, heInterp, hpInterp, hw, hInputFinal, hf, hi, hr, ht⟩ :=
    interpolationCode_correct (allPairs N) (interpolationPrefix k) [.halt] 0 q M C d products output ready
      (by simp [ready, interpolationPrefix_length])
      (by simpa [ready, prepared, preparedState, hD, C] using hiZero 33 (by omega))
      (by simpa [ready, prepared, preparedState, hProducts] using hiZero 34 (by omega))
      (by simpa [ready, prepared, preparedState, hD] using hiZero 35 (by omega))
      (by simpa [ready, prepared, preparedState, hOutput] using hiZero 36 (by omega))
      (by simpa [ready, prepared, preparedState, hD, C] using hiZero 37 (by omega))
      (shifted_product_fits k d hk hd) hDegree hInputs hZeros hSeparate
  have hInterp : execute full ti ready = some final := by
    simpa only [full, interpolationProgram, interpolationPrefix_length, N] using heInterp
  have hTrace : execute full (13 + tz + 1 + ti) s = some final := by
    rw [execute_add, execute_add, execute_add, hPrepare, Option.bind_some, heZero,
      Option.bind_some, hBridge, Option.bind_some]
    exact hInterp
  have hp : final.pc = 22 + 37 * (N * N) := by
    simpa [interpolationPrefix_length, allPairs_length] using hpInterp
  refine ⟨13 + tz + 1 + ti, final, hTrace, ?_, hp, ?_, hInputFinal, ?_, ?_, ?_, ?_⟩
  · let before := interpolationPrefix k ++ interpolationCode (allPairs N) 22
    have hLength : before.length = 22 + 37 * (N * N) := by
      simp [before, interpolationPrefix_length, interpolationCode_length, allPairs_length]
    change (before ++ [.halt])[final.pc]? = some .halt
    rw [hp, ← hLength]
    exact instruction_at_prefix before [] .halt
  · rw [addTerms_allPairs k d q] at hw
    exact hw
  · intro address hA
    exact (hf address hA).trans (hfZero address hA)
  · intro r hR
    rw [hi r (by omega)]
    change zeroed.indices r = s.indices r
    rw [hiZero r (by omega)]
    simp [prepared, preparedState, Function.update_of_ne (by omega : r ≠ 0),
      Function.update_of_ne (by omega : r ≠ 16), Function.update_of_ne (by omega : r ≠ 25),
      Function.update_of_ne (by omega : r ≠ 26), Function.update_of_ne (by omega : r ≠ 27),
      Function.update_of_ne (by omega : r ≠ 28), Function.update_of_ne (by omega : r ≠ 33),
      Function.update_of_ne (by omega : r ≠ 35), Function.update_of_ne (by omega : r ≠ 37)]
  · intro r hR
    rw [hr r hR]
    exact hrZero r (by omega)
  · have ht' : ti ≤ (N * N) * (22 * C + 16) := by simpa [allPairs_length] using ht
    change 13 + tz + 1 + ti ≤ 8 * M + 19 + (N * N) * (22 * C + 16)
    omega

theorem interpolation_clock_linear (k d : ℕ) (hd : 1 ≤ d) :
    8 * outputCount k d + 19 + ((2 * k - 1) * (2 * k - 1)) * (22 * productCount d + 16) ≤
      (16 * k + 60 * ((2 * k - 1) * (2 * k - 1)) + 19) * d := by
  have hC : productCount d ≤ 2 * d := Nat.sub_le _ _
  have hM : outputCount k d ≤ 2 * (k * d) := Nat.sub_le _ _
  have hInner : 22 * productCount d + 16 ≤ 60 * d := by omega
  have hTerm := Nat.mul_le_mul_left ((2 * k - 1) * (2 * k - 1)) hInner
  have hBase : 8 * outputCount k d + 19 ≤ (16 * k + 19) * d := by nlinarith
  calc
    _ ≤ (16 * k + 19) * d + ((2 * k - 1) * (2 * k - 1)) * (60 * d) := Nat.add_le_add hBase hTerm
    _ = _ := by ring

theorem interpolationProgram_in_caller (before after : Program) (stop : Instruction)
    (k d products output : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (q : Fin (2 * k - 1) → Polynomial ℂ) (s : MachineState) (hpc : s.pc = before.length)
    (hD : s.indices 12 = d) (hProducts : s.indices 34 = products) (hOutput : s.indices 36 = output)
    (hDegree : ∀ j, (q j).degree < productCount d)
    (hInput : ∀ j : Fin (2 * k - 1), ∀ t < productCount d,
      complexWord s.memory (products + 2 * productCount d * j.val) t = (q j).coeff t)
    (hSeparate : output + 2 * outputCount k d ≤ products ∨
      products + 2 * productCount d * (2 * k - 1) ≤ output) :
    ∃ steps final, execute (embedProgram before (interpolationProgram k) after stop) steps s = some final ∧
      (embedProgram before (interpolationProgram k) after stop)[final.pc]? = some stop ∧
      final.pc = before.length + (22 + 37 * ((2 * k - 1) * (2 * k - 1))) ∧
      (∀ t < outputCount k d, complexWord final.memory output t = (combineProducts k d q).coeff t) ∧
      (∀ j : Fin (2 * k - 1), ∀ t < productCount d,
        complexWord final.memory (products + 2 * productCount d * j.val) t = (q j).coeff t) ∧
      (∀ address, address < output ∨ output + 2 * outputCount k d ≤ address → final.memory address = s.memory address) ∧
      (∀ r, 38 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 10 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ (16 * k + 60 * ((2 * k - 1) * (2 * k - 1)) + 19) * d := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hw, hInputFinal, hf, hi, hr, ht⟩ :=
    interpolationProgram_correct k d products output hk hd q source rfl hD hProducts hOutput
      hDegree hInput hSeparate
  have hStart : relocateState before.length source = s := by
    cases s
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hw, hInputFinal, hf, hi, hr,
    ht.trans (interpolation_clock_linear k d hd)⟩
  · have h := embedProgram_execute before (interpolationProgram k) after stop steps source final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before (interpolationProgram k) after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAToomInterpolationProgram
