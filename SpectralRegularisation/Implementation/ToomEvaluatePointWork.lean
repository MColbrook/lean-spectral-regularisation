module

/- Actual ordinary-array evaluation of all coefficients of one Toom point.
The coefficient kernel is repeated by a charged counted loop. -/
public import SpectralRegularisation
public import SpectralRegularisation.Implementation.ToomEvaluateCoefficientWork

@[expose] public section

noncomputable section

namespace NLAToomEvaluatePoint

open DeterministicSpectralRegularisation NLAToomStridedGather
open NLAFixedArityToom NLAToomEvaluateCoefficient
open NLARealRegisterFrames

def pointPrefix : Program := [
  .indexLiteral 10 0 1,
  .indexLiteral 23 1 2,
  .indexLiteral 24 2 3,
  .indexAdd 22 19 10 4,
  .indexBranchLT 10 12 5 53,
  .indexMul 16 10 24 6,
  .indexAdd 16 18 16 7]

def pointAfter : Program := [
  .indexAdd 22 22 23 50,
  .write 22 1 51,
  .indexAdd 22 22 23 52,
  .indexAdd 10 10 23 4,
  .halt]

def pointProgram : Program :=
  embedProgram pointPrefix coefficientProgram pointAfter (.write 22 0 49)

theorem pointPrefix_length : pointPrefix.length = 7 := by decide

theorem pointProgram_length : pointProgram.length = 54 := by decide

def coefficientEntry (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update s.indices 16 (s.indices 18 + s.indices 10 * s.indices 24)}

theorem coefficientEntry_execute (s : MachineState) (hpc : s.pc = 5) :
    execute pointProgram 2 s = some (coefficientEntry s) := by
  simp [execute, step, pointProgram, pointPrefix, embedProgram, coefficientEntry, hpc]

def storedPoint (s : MachineState) : MachineState :=
  {s with
    pc := 52
    indices := Function.update s.indices 22 (s.indices 22 + 2)
    memory := Function.update (Function.update s.memory (s.indices 22) (s.registers 0))
      (s.indices 22 + 1) (s.registers 1)}

theorem storedPoint_execute (s : MachineState) (hpc : s.pc = 48) (hOne : s.indices 23 = 1) :
    execute pointProgram 4 s = some (storedPoint s) := by
  simp [execute, step, pointProgram, pointPrefix, pointAfter, embedProgram,
    coefficientProgram, evaluationPrefix, gatherProgram, NLAComplexHorner.hornerProgram,
    relocateInstruction, storedPoint, hpc, hOne, Function.update_apply]

theorem storedPoint_word (s : MachineState) (destination : ℕ) (hPtr : s.indices 22 = destination) :
    complexWord (storedPoint s).memory destination 0 = NLAComplexHorner.outputValue s := by
  apply Complex.ext <;> simp [complexWord, storedPoint, hPtr, NLAComplexHorner.outputValue]

theorem storedPoint_outside (s : MachineState) (a : ℕ)
    (hA : a ≠ s.indices 22) (hB : a ≠ s.indices 22 + 1) :
    (storedPoint s).memory a = s.memory a := by
  simp [storedPoint, Function.update_of_ne hA, Function.update_of_ne hB]

theorem coefficient_in_caller (before after : Program) (stop : Instruction)
    (p : Polynomial ℂ) (k d t base temporary : ℕ) (v : ℂ) (s : MachineState)
    (ht : t < d) (hpc : s.pc = before.length) (hK : s.indices 0 = k)
    (hSource : s.indices 16 = base + 2 * t) (hTemporary : s.indices 17 = temporary)
    (hStride : s.indices 20 = d) (hV : NLAComplexHorner.inputValue s = v)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hSeparate : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary) :
    ∃ steps final, execute (embedProgram before coefficientProgram after stop) steps s = some final ∧
      (embedProgram before coefficientProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 41 ∧
      NLAComplexHorner.outputValue final =
        (blockEvaluation v (fun i : Fin k => chunk p d i.val)).coeff t ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ a, a < temporary ∨ temporary + 2 * k ≤ a → final.memory a = s.memory a) ∧
      final.indices 0 = k ∧
      (∀ r, 7 ≤ r → r ≠ 15 → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 25 * k + 18 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hv, hm, hf, hn, hi, hr, hcost⟩ :=
    coefficientProgram_correct p k d t base temporary v initial ht rfl hK hSource
      hTemporary hStride hV hMemory hSeparate
  have hStart : relocateState before.length initial = s := by
    cases s
    simp_all only [initial, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hv, hm, hf, hn, hi, hr, hcost⟩
  · have h := embedProgram_execute before coefficientProgram after stop steps initial final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before coefficientProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

structure PointInv (p : Polynomial ℂ) (k d base temporary destination : ℕ)
    (v : ℂ) (memory : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = k
  temporaryPtr : s.indices 17 = temporary
  source : s.indices 18 = base
  stride : s.indices 20 = d
  two : s.indices 24 = 2
  pointer : s.indices 22 = destination + 2 * j
  value : NLAComplexHorner.inputValue s = v
  original : ∀ i < k * d, complexWord s.memory base i = p.coeff i
  written : ∀ i < j, complexWord s.memory destination i =
    (blockEvaluation v (fun a : Fin k => chunk p d a.val)).coeff i
  outside : ∀ a, (a < temporary ∨ temporary + 2 * k ≤ a) →
    (a < destination ∨ destination + 2 * j ≤ a) → s.memory a = memory a

theorem point_loop (p : Polynomial ℂ) (k d base temporary destination : ℕ)
    (v : ℂ) (memory : ℕ → ℝ)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d ≤ base ∨ base + 2 * (k * d) ≤ destination)
    (hDestTemp : destination + 2 * d ≤ temporary ∨ temporary + 2 * k ≤ destination)
    (s : MachineState) (hpc : s.pc = 4) (hZero : s.indices 10 = 0)
    (hD : s.indices 12 = d) (hOne : s.indices 23 = 1)
    (hInv : PointInv p k d base temporary destination v memory 0 s) :
    ∃ steps final, execute pointProgram steps s = some final ∧ final.pc = 53 ∧
      PointInv p k d base temporary destination v memory d {final with pc := 4} ∧
      steps ≤ d * (25 * k + 26) + 1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j < d → a.pc = 4 → a.indices 10 = j →
      a.indices 12 = d → a.indices 23 = 1 → PointInv p k d base temporary destination v memory j a →
      ∃ (t : ℕ) (b : MachineState), execute pointProgram t {a with pc := 5} = some b ∧
        t ≤ 25 * k + 24 ∧ b.pc = 52 ∧ b.indices 10 = j ∧ b.indices 12 = d ∧ b.indices 23 = 1 ∧
        PointInv p k d base temporary destination v memory (j + 1) (countedLoopBump b 10 23 4) := by
    intro j a hj hpa hca hda hoa ha
    let entry := coefficientEntry {a with pc := 5}
    have hEntry : execute pointProgram 2 {a with pc := 5} = some entry :=
      coefficientEntry_execute _ rfl
    have hEntrySource : entry.indices 16 = base + 2 * j := by
      simp [entry, coefficientEntry, ha.source, hca, ha.two, Nat.mul_comm]
    obtain ⟨tc, evaluated, he, hstop, hp, hv, hm, hf, hn, hi, hr, hcost⟩ :=
      coefficient_in_caller pointPrefix pointAfter (.write 22 0 49) p k d j base temporary v entry
        hj rfl (by simpa [entry, coefficientEntry] using ha.count) hEntrySource
        (by simpa [entry, coefficientEntry] using ha.temporaryPtr)
        (by simpa [entry, coefficientEntry] using ha.stride)
        ha.value ha.original hTempSource
    change execute pointProgram tc entry = some evaluated at he
    have hp' : evaluated.pc = 48 := by simpa [pointPrefix] using hp
    have hIndex (r : ℕ) (hR : 7 ≤ r) (h15 : r ≠ 15) (h16 : r ≠ 16) :
        evaluated.indices r = a.indices r := by
      rw [hi r hR h15]
      simp [entry, coefficientEntry, Function.update_of_ne h16]
    have hPtr : evaluated.indices 22 = destination + 2 * j :=
      (hIndex 22 (by omega) (by omega) (by omega)).trans ha.pointer
    have hOneEval : evaluated.indices 23 = 1 :=
      (hIndex 23 (by omega) (by omega) (by omega)).trans hoa
    have hStore := storedPoint_execute evaluated hp' hOneEval
    let b := storedPoint evaluated
    have hFull : execute pointProgram (2 + tc + 4) {a with pc := 5} = some b := by
      rw [execute_add, execute_add, hEntry, Option.bind_some, he, Option.bind_some]
      exact hStore
    have hFinalIndex (r : ℕ) (hR : 7 ≤ r) (h15 : r ≠ 15) (h16 : r ≠ 16)
        (h22 : r ≠ 22) : b.indices r = a.indices r := by
      simpa [b, storedPoint, Function.update_of_ne h22] using hIndex r hR h15 h16
    have hSame (address : ℕ) (hT : address < temporary ∨ temporary + 2 * k ≤ address)
        (h0 : address ≠ destination + 2 * j) (h1 : address ≠ destination + 2 * j + 1) :
        b.memory address = a.memory address := by
      rw [show b.memory address = evaluated.memory address from
        storedPoint_outside evaluated address (by simpa [hPtr] using h0) (by simpa [hPtr] using h1)]
      exact hf address hT
    refine ⟨2 + tc + 4, b, hFull, by omega, rfl,
      (hFinalIndex 10 (by omega) (by omega) (by omega) (by omega)).trans hca,
      (hFinalIndex 12 (by omega) (by omega) (by omega) (by omega)).trans hda,
      (hFinalIndex 23 (by omega) (by omega) (by omega) (by omega)).trans hoa, ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change b.indices 0 = k
      simpa [b, storedPoint] using hn
    · change Function.update b.indices 10 (b.indices 10 + b.indices 23) 17 = temporary
      rw [Function.update_of_ne (by omega : (17 : ℕ) ≠ 10),
        hFinalIndex 17 (by omega) (by omega) (by omega) (by omega)]
      exact ha.temporaryPtr
    · change Function.update b.indices 10 (b.indices 10 + b.indices 23) 18 = base
      rw [Function.update_of_ne (by omega : (18 : ℕ) ≠ 10),
        hFinalIndex 18 (by omega) (by omega) (by omega) (by omega)]
      exact ha.source
    · change Function.update b.indices 10 (b.indices 10 + b.indices 23) 20 = d
      rw [Function.update_of_ne (by omega : (20 : ℕ) ≠ 10),
        hFinalIndex 20 (by omega) (by omega) (by omega) (by omega)]
      exact ha.stride
    · change Function.update b.indices 10 (b.indices 10 + b.indices 23) 24 = 2
      rw [Function.update_of_ne (by omega : (24 : ℕ) ≠ 10),
        hFinalIndex 24 (by omega) (by omega) (by omega) (by omega)]
      exact ha.two
    · change Function.update b.indices 10 (b.indices 10 + b.indices 23) 22 = _
      simp [b, storedPoint, hPtr, Nat.mul_add, Nat.add_assoc]
    · change NLAComplexHorner.inputValue evaluated = v
      change (⟨evaluated.registers 8, evaluated.registers 9⟩ : ℂ) = v
      rw [hr 8 (by omega), hr 9 (by omega)]
      exact ha.value
    · intro i hI
      change complexWord b.memory base i = p.coeff i
      have h0 : b.memory (base + 2 * i) = evaluated.memory (base + 2 * i) :=
        storedPoint_outside evaluated _ (by rw [hPtr]; rcases hDestSource with h | h <;> omega)
          (by rw [hPtr]; rcases hDestSource with h | h <;> omega)
      have h1 : b.memory (base + 2 * i + 1) = evaluated.memory (base + 2 * i + 1) :=
        storedPoint_outside evaluated _ (by rw [hPtr]; rcases hDestSource with h | h <;> omega)
          (by rw [hPtr]; rcases hDestSource with h | h <;> omega)
      have hw : complexWord b.memory base i = complexWord evaluated.memory base i := by
        apply Complex.ext <;> dsimp [complexWord] <;> assumption
      exact hw.trans (hm i hI)
    · intro i hI
      change complexWord b.memory destination i = _
      by_cases hOld : i < j
      · have h0 := hSame (destination + 2 * i)
          (by rcases hDestTemp with h | h <;> omega) (by omega) (by omega)
        have h1 := hSame (destination + 2 * i + 1)
          (by rcases hDestTemp with h | h <;> omega) (by omega) (by omega)
        have hw : complexWord b.memory destination i = complexWord a.memory destination i := by
          apply Complex.ext <;> dsimp [complexWord] <;> assumption
        exact hw.trans (ha.written i hOld)
      · have hEq : i = j := by omega
        subst i
        have hw := storedPoint_word evaluated (destination + 2 * j) hPtr
        have hShift : complexWord b.memory destination j =
            complexWord b.memory (destination + 2 * j) 0 := by
          apply Complex.ext <;> simp [complexWord]
        exact hShift.trans (hw.trans hv)
    · intro address hT hD
      change b.memory address = memory address
      rw [hSame address hT (by omega) (by omega)]
      exact ha.outside address hT (by omega)
  obtain ⟨steps, final, he, hp, hc, hd, ho, hi, ht⟩ :=
    countedLoop_execution pointProgram 10 12 23 4 5 52 53 d (25 * k + 24)
      (by omega) (by omega) (by rfl) (by rfl)
      (PointInv p k d base temporary destination v memory) hBody d 0 s (by omega)
      hpc hZero hD hOne hInv
  exact ⟨steps, final, he, hp, hi, by omega⟩

def readyPoint (s : MachineState) (destination : ℕ) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update
      (Function.update s.indices 10 0) 23 1) 24 2) 22 destination}

theorem readyPoint_execute (s : MachineState) (destination : ℕ)
    (hpc : s.pc = 0) (hDestination : s.indices 19 = destination) :
    execute pointProgram 4 s = some (readyPoint s destination) := by
  simp [execute, step, pointProgram, pointPrefix, embedProgram, readyPoint, hpc, hDestination]

theorem point_index_writes : programIndexWritesBelow pointProgram 25 := by
  unfold programIndexWritesBelow
  decide

theorem point_real_writes : programRealWritesBelow pointProgram 7 := by
  unfold programRealWritesBelow
  decide

/-- One complete evaluation point, written as an ordinary ascending complex
coefficient table. Every coefficient address, call, store and loop transition
is charged; the temporary gather buffer is the only additional write region. -/
theorem pointProgram_correct (p : Polynomial ℂ) (k d base temporary destination : ℕ)
    (v : ℂ) (s : MachineState) (hpc : s.pc = 0)
    (hK : s.indices 0 = k) (hD : s.indices 12 = d)
    (hTemporary : s.indices 17 = temporary) (hSource : s.indices 18 = base)
    (hDestination : s.indices 19 = destination) (hStride : s.indices 20 = d)
    (hV : NLAComplexHorner.inputValue s = v)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d ≤ base ∨ base + 2 * (k * d) ≤ destination)
    (hDestTemp : destination + 2 * d ≤ temporary ∨ temporary + 2 * k ≤ destination) :
    ∃ steps final, execute pointProgram steps s = some final ∧ Halted pointProgram final ∧
      final.pc = 53 ∧
      (∀ i < d, complexWord final.memory destination i =
        (blockEvaluation v (fun a : Fin k => chunk p d a.val)).coeff i) ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ address, (address < temporary ∨ temporary + 2 * k ≤ address) →
        (address < destination ∨ destination + 2 * d ≤ address) → final.memory address = s.memory address) ∧
      final.indices 0 = k ∧ (∀ r, 25 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ d * (25 * k + 26) + 5 := by
  let ready := readyPoint s destination
  have hi : PointInv p k d base temporary destination v s.memory 0 ready := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [ready, readyPoint] using hK
    · simpa [ready, readyPoint] using hTemporary
    · simpa [ready, readyPoint] using hSource
    · simpa [ready, readyPoint] using hStride
    · simp [ready, readyPoint]
    · simp [ready, readyPoint]
    · exact hV
    · exact hMemory
    · intro i hI
      omega
    · intro address hT hO
      rfl
  obtain ⟨t, final, he, hp, hInv, hcost⟩ := point_loop p k d base temporary destination v s.memory
    hTempSource hDestSource hDestTemp ready rfl (by simp [ready, readyPoint])
    (by simpa [ready, readyPoint] using hD) (by simp [ready, readyPoint]) hi
  have hFull : execute pointProgram (4 + t) s = some final := by
    rw [execute_add, readyPoint_execute s destination hpc hDestination, Option.bind_some]
    exact he
  refine ⟨4 + t, final, hFull, by simp [Halted, hp, pointProgram, pointPrefix, pointAfter,
    coefficientProgram, evaluationPrefix, gatherProgram, NLAComplexHorner.hornerProgram,
    embedProgram, relocateInstruction], hp, hInv.written, hInv.original, hInv.outside,
    hInv.count, ?_, ?_, by omega⟩
  · exact execute_keeps_large_indices pointProgram 25 (4 + t) s final point_index_writes hFull
  · exact execute_keeps_large_reals pointProgram 7 (4 + t) s final point_real_writes hFull

theorem pointProgram_in_caller (before after : Program) (stop : Instruction)
    (p : Polynomial ℂ) (k d base temporary destination : ℕ) (v : ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hK : s.indices 0 = k) (hD : s.indices 12 = d)
    (hTemporary : s.indices 17 = temporary) (hSource : s.indices 18 = base)
    (hDestination : s.indices 19 = destination) (hStride : s.indices 20 = d)
    (hV : NLAComplexHorner.inputValue s = v)
    (hMemory : ∀ i < k * d, complexWord s.memory base i = p.coeff i)
    (hTempSource : temporary + 2 * k ≤ base ∨ base + 2 * (k * d + d) ≤ temporary)
    (hDestSource : destination + 2 * d ≤ base ∨ base + 2 * (k * d) ≤ destination)
    (hDestTemp : destination + 2 * d ≤ temporary ∨ temporary + 2 * k ≤ destination) :
    ∃ steps final, execute (embedProgram before pointProgram after stop) steps s = some final ∧
      (embedProgram before pointProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 53 ∧
      (∀ i < d, complexWord final.memory destination i =
        (blockEvaluation v (fun a : Fin k => chunk p d a.val)).coeff i) ∧
      (∀ i < k * d, complexWord final.memory base i = p.coeff i) ∧
      (∀ address, (address < temporary ∨ temporary + 2 * k ≤ address) →
        (address < destination ∨ destination + 2 * d ≤ address) → final.memory address = s.memory address) ∧
      final.indices 0 = k ∧ (∀ r, 25 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧
      steps ≤ d * (25 * k + 26) + 5 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hw, hm, hf, hn, hi, hr, ht⟩ :=
    pointProgram_correct p k d base temporary destination v initial rfl hK hD hTemporary
      hSource hDestination hStride hV hMemory hTempSource hDestSource hDestTemp
  have hStart : relocateState before.length initial = s := by
    cases s
    simp_all only [initial, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hw, hm, hf, hn, hi, hr, ht⟩
  · have h := embedProgram_execute before pointProgram after stop steps initial final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before pointProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAToomEvaluatePoint
