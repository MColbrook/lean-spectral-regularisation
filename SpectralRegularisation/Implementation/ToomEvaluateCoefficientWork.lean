module

/- Actual gather/Horner composition for one stored Toom evaluation coefficient.
Every source coefficient is read from the ordinary input array. -/
public import SpectralRegularisation
public import SpectralRegularisation.Implementation.ToomStridedGatherWork
public import SpectralRegularisation.Implementation.ToomCoefficientSemanticsWork

@[expose] public section

noncomputable section

namespace NLAToomEvaluateCoefficient

open DeterministicSpectralRegularisation NLAToomStridedGather
open NLAFixedArityToom NLAToomCoefficientSemantics

def evaluationPrefix : Program :=
  embedProgram [] gatherProgram [.indexAdd 15 17 6 20] (.indexLiteral 6 0 19)

def coefficientProgram : Program :=
  embedProgram evaluationPrefix NLAComplexHorner.hornerProgram [] .halt

theorem evaluationPrefix_length : evaluationPrefix.length = 20 := by decide

theorem coefficientProgram_length : coefficientProgram.length = 42 := by decide

def afterGather : Program := [.indexAdd 15 17 6 20] ++
  NLAComplexHorner.hornerProgram.map (relocateInstruction 20 .halt)

theorem coefficientProgram_as_gather : coefficientProgram =
    embedProgram [] gatherProgram afterGather (.indexLiteral 6 0 19) := by rfl

def bridgeState (s : MachineState) : MachineState :=
  {s with pc := 20
          indices := Function.update (Function.update s.indices 6 0) 15 (s.indices 17)}

theorem bridge_execute (s : MachineState) (hpc : s.pc = 18) :
    execute coefficientProgram 2 s = some (bridgeState s) := by
  simp [execute, step, coefficientProgram, evaluationPrefix, embedProgram,
    gatherProgram, NLAComplexHorner.hornerProgram, relocateInstruction, bridgeState, hpc]

theorem shifted_complexWord (memory : ℕ → ℝ) (base d i t : ℕ) :
    complexWord memory (base + 2 * t) (d * i) = complexWord memory base (d * i + t) := by
  apply Complex.ext <;> dsimp [complexWord] <;> congr 1 <;> ring

/-- A single fixed42-entry kernel: strided input gather, charged bridge, and
the actual Horner program. The original coefficient array is protected. -/
theorem coefficientProgram_correct (p : Polynomial ℂ) (k d t base temporary : ℕ) (v : ℂ)
    (s : MachineState) (ht : t < d) (hpc : s.pc = 0) (hK : s.indices 0 = k)
    (hSource : s.indices 16 = base + 2 * t) (hTemporary : s.indices 17 = temporary)
    (hStride : s.indices 20 = d) (hV : NLAComplexHorner.inputValue s = v)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hSeparate : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary) :
    ∃ steps final, execute coefficientProgram steps s = some final ∧
      Halted coefficientProgram final ∧ final.pc = 41 ∧
      NLAComplexHorner.outputValue final =
        (blockEvaluation v (fun i : Fin k => chunk p d i.val)).coeff t ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ a, a < temporary ∨ temporary + 2 * k ≤ a → final.memory a = s.memory a) ∧
      final.indices 0 = k ∧
      (∀ r, 7 ≤ r → r ≠ 15 → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 25 * k + 18 := by
  have hSeparateGather : temporary + 2 * k ≤ base + 2 * t ∨
      base + 2 * t + 2 * d * k ≤ temporary := by
    rcases hSeparate with hBefore | hAfter
    · exact Or.inl (by omega)
    · right
      nlinarith
  obtain ⟨tg, gathered, hg, hstop, hpg, hWords, hOutside, hCount, hIndices, hRegisters, htg⟩ :=
    gatherProgram_in_caller [] afterGather (.indexLiteral 6 0 19) k (base + 2 * t)
      temporary d s hpc hK hSource hTemporary hStride (by omega) hSeparateGather
  rw [← coefficientProgram_as_gather] at hg
  change gathered.pc = 18 at hpg
  have hBridge := bridge_execute gathered hpg
  have hBase : (bridgeState gathered).indices 15 = temporary := by
    simp [bridgeState, hIndices 17 (by omega), hTemporary]
  have hN : (bridgeState gathered).indices 0 = k := by simpa [bridgeState] using hCount
  have hValue : NLAComplexHorner.inputValue (bridgeState gathered) = v := by
    change (⟨gathered.registers 8, gathered.registers 9⟩ : ℂ) = v
    rw [hRegisters 8 (by omega), hRegisters 9 (by omega)]
    exact hV
  have hTable : ∀ i < k, complexWord (bridgeState gathered).memory temporary i =
      p.coeff (d * i + t) := by
    intro i hi
    change complexWord gathered.memory temporary i = _
    rw [hWords i hi, shifted_complexWord]
    apply hMemory
    have hMul := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hi)
    nlinarith
  obtain ⟨final, hh, hStopFinal, hpFinal, hOut, hMem, hCountFinal, hPointer,
      hIndicesFinal, hRegistersFinal⟩ :=
    NLAComplexHorner.hornerProgram_in_caller evaluationPrefix [] .halt k temporary
      (fun i => p.coeff (d * i + t)) v (bridgeState gathered) rfl hN hBase hValue
      (by intro i hi; exact ⟨congrArg Complex.re (hTable i hi), congrArg Complex.im (hTable i hi)⟩)
  change execute coefficientProgram (14 * k + 8) (bridgeState gathered) = some final at hh
  have hFull : execute coefficientProgram (tg + 2 + (14 * k + 8)) s = some final := by
    rw [execute_add, execute_add, hg, Option.bind_some, hBridge, Option.bind_some]
    exact hh
  have hMemoryFinal : final.memory = gathered.memory := hMem
  have hOutsideFinal : ∀ a, a < temporary ∨ temporary + 2 * k ≤ a → final.memory a = s.memory a := by
    intro a ha
    rw [hMemoryFinal]
    exact hOutside a ha
  refine ⟨tg + 2 + (14 * k + 8), final, hFull, ?_, ?_, ?_, ?_, hOutsideFinal,
    hCountFinal, ?_, ?_, by omega⟩
  · exact hStopFinal
  · simpa only [evaluationPrefix_length] using hpFinal
  · rw [hOut, NLAComplexHorner.hornerValue_eq_sum, evaluated_chunks_coeff p k d t v ht]
    simp only [Nat.zero_add, Finset.sum_range, mul_comm]
  · intro i hi
    have hRe := hOutsideFinal (base + 2 * i) (by rcases hSeparate with h | h <;> omega)
    have hIm := hOutsideFinal (base + 2 * i + 1) (by rcases hSeparate with h | h <;> omega)
    have hWord : complexWord final.memory base i = complexWord s.memory base i := by
      apply Complex.ext <;> dsimp [complexWord] <;> assumption
    exact hWord.trans (hMemory i hi)
  · intro r hr hR
    rw [hIndicesFinal r (by omega)]
    simp only [bridgeState, Function.update_of_ne hR,
      Function.update_of_ne (by omega : r ≠ 6)]
    exact hIndices r hr
  · intro r hr
    exact (hRegistersFinal r hr).trans (hRegisters r (by omega))

end NLAToomEvaluateCoefficient
