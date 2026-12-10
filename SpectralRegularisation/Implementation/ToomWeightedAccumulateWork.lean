module

/- Actual uniform weighted complex-array accumulation for Toom interpolation.
This module does not supply rational weights or a recursive dispatcher. -/
public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLAToomWeightedAccumulate

open DeterministicSpectralRegularisation NLARealRegisterFrames

def complexWord (memory : ℕ → ℝ) (base i : ℕ) : ℂ :=
  ⟨memory (base + 2 * i), memory (base + 2 * i + 1)⟩

def inputValue (s : MachineState) : ℂ := ⟨s.registers 8, s.registers 9⟩

def outputValue (s : MachineState) : ℂ := ⟨s.registers 0, s.registers 1⟩

/-- count=index0, source16, destination17, complex scalar real8/9. -/
def accumulateProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexAdd 3 16 1 3,
  .indexAdd 5 17 1 4,
  .indexBranchLT 1 0 5 26,
  .read 2 3 6,
  .indexAdd 3 3 2 7,
  .read 3 3 8,
  .indexAdd 3 3 2 9,
  .read 0 5 10,
  .indexAdd 5 5 2 11,
  .read 1 5 12,
  .indexSub 5 5 2 13,
  .mul 4 8 2 14,
  .mul 5 9 3 15,
  .sub 4 4 5 16,
  .mul 5 8 3 17,
  .mul 6 9 2 18,
  .add 5 5 6 19,
  .add 0 0 4 20,
  .add 1 1 5 21,
  .write 5 0 22,
  .indexAdd 5 5 2 23,
  .write 5 1 24,
  .indexAdd 5 5 2 25,
  .indexAdd 1 1 2 4,
  .halt]

theorem accumulateProgram_length : accumulateProgram.length = 27 := by decide

def loadSource (s : MachineState) (v : ℂ) : MachineState :=
  {s with pc := 9
          registers := Function.update (Function.update s.registers 2 v.re) 3 v.im
          indices := Function.update s.indices 3 (s.indices 3 + 2)}

def loadOld (s : MachineState) (v : ℂ) : MachineState :=
  {s with pc := 13
          registers := Function.update (Function.update s.registers 0 v.re) 1 v.im}

def multiplied (s : MachineState) : MachineState :=
  {s with pc := 19
          registers := Function.update (Function.update (Function.update (Function.update
            (Function.update (Function.update s.registers 4 (s.registers 8 * s.registers 2))
              5 (s.registers 9 * s.registers 3))
              4 (s.registers 8 * s.registers 2 - s.registers 9 * s.registers 3))
              5 (s.registers 8 * s.registers 3))
              6 (s.registers 9 * s.registers 2))
              5 (s.registers 8 * s.registers 3 + s.registers 9 * s.registers 2)}

def added (s : MachineState) : MachineState :=
  {s with pc := 21
          registers := Function.update (Function.update s.registers 0
            (s.registers 0 + s.registers 4)) 1 (s.registers 1 + s.registers 5)}

def stored (s : MachineState) : MachineState :=
  {s with pc := 25
          indices := Function.update s.indices 5 (s.indices 5 + 2)
          memory := Function.update (Function.update s.memory (s.indices 5) (s.registers 0))
            (s.indices 5 + 1) (s.registers 1)}

def rowResult (s : MachineState) (v old : ℂ) : MachineState :=
  stored (added (multiplied (loadOld (loadSource s v) old)))

theorem load_source_execute (s : MachineState) (v : ℂ) (hpc : s.pc = 5)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 3) = v.re)
    (hIm : s.memory (s.indices 3 + 1) = v.im) :
    execute accumulateProgram 4 s = some (loadSource s v) := by
  simp [execute, step, accumulateProgram, loadSource, hpc, hOne, hRe, hIm, Nat.add_assoc]

theorem load_old_execute (s : MachineState) (v : ℂ) (hpc : s.pc = 9)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 5) = v.re)
    (hIm : s.memory (s.indices 5 + 1) = v.im) :
    execute accumulateProgram 4 s = some (loadOld s v) := by
  simp [execute, step, accumulateProgram, loadOld, hpc, hOne, hRe, hIm]

theorem multiplied_execute (s : MachineState) (hpc : s.pc = 13) :
    execute accumulateProgram 6 s = some (multiplied s) := by
  simp [execute, step, accumulateProgram, multiplied, hpc]

theorem added_execute (s : MachineState) (hpc : s.pc = 19) :
    execute accumulateProgram 2 s = some (added s) := by
  simp [execute, step, accumulateProgram, added, hpc]

theorem stored_execute (s : MachineState) (hpc : s.pc = 21) (hOne : s.indices 2 = 1) :
    execute accumulateProgram 4 s = some (stored s) := by
  simp [execute, step, accumulateProgram, stored, hpc, hOne, Nat.add_assoc]

theorem rowResult_execute (s : MachineState) (v old : ℂ) (hpc : s.pc = 5)
    (hOne : s.indices 2 = 1) (hRe : s.memory (s.indices 3) = v.re)
    (hIm : s.memory (s.indices 3 + 1) = v.im)
    (hOldRe : s.memory (s.indices 5) = old.re) (hOldIm : s.memory (s.indices 5 + 1) = old.im) :
    execute accumulateProgram 20 s = some (rowResult s v old) := by
  have hLoad := load_source_execute s v hpc hOne hRe hIm
  have hOld := load_old_execute (loadSource s v) old rfl (by simpa [loadSource] using hOne)
    hOldRe hOldIm
  have hMul := multiplied_execute (loadOld (loadSource s v) old) rfl
  have hAdd := added_execute (multiplied (loadOld (loadSource s v) old)) rfl
  have hStore := stored_execute (added (multiplied (loadOld (loadSource s v) old))) rfl
    (by simpa [added, multiplied, loadOld, loadSource] using hOne)
  rw [show 20 = 4 + 4 + 6 + 2 + 4 by omega, execute_add, execute_add, execute_add,
    execute_add, hLoad, Option.bind_some, hOld, Option.bind_some, hMul, Option.bind_some,
    hAdd, Option.bind_some]
  exact hStore

theorem rowResult_value (s : MachineState) (v old : ℂ) :
    outputValue (rowResult s v old) = old + inputValue s * v := by
  apply Complex.ext <;>
    simp [rowResult, stored, added, multiplied, loadOld, loadSource, outputValue,
      inputValue, Complex.mul_re, Complex.mul_im]

theorem rowResult_memory (s : MachineState) (v old : ℂ) :
    (rowResult s v old).memory =
      Function.update (Function.update s.memory (s.indices 5) (old + inputValue s * v).re)
        (s.indices 5 + 1) (old + inputValue s * v).im := by
  have hr := congrArg Complex.re (rowResult_value s v old)
  have hi := congrArg Complex.im (rowResult_value s v old)
  change Function.update (Function.update s.memory (s.indices 5)
    ((rowResult s v old).registers 0)) (s.indices 5 + 1) ((rowResult s v old).registers 1) = _
  rw [show (rowResult s v old).registers 0 = (old + inputValue s * v).re from hr,
      show (rowResult s v old).registers 1 = (old + inputValue s * v).im from hi]

theorem rowResult_frames (s : MachineState) (v old : ℂ) :
    (rowResult s v old).pc = 25 ∧
    (rowResult s v old).indices 3 = s.indices 3 + 2 ∧
    (rowResult s v old).indices 5 = s.indices 5 + 2 ∧
    (∀ i, i ≠ 3 → i ≠ 5 → (rowResult s v old).indices i = s.indices i) ∧
    inputValue (rowResult s v old) = inputValue s := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp [rowResult, stored, added, multiplied, loadOld, loadSource]
  · simp [rowResult, stored, added, multiplied, loadOld, loadSource]
  · intro i hi3 hi5
    simp [rowResult, stored, added, multiplied, loadOld, loadSource, hi3, hi5]
  · simp [rowResult, stored, added, multiplied, loadOld, loadSource, inputValue]

theorem rowResult_pc_update (s : MachineState) (v old : ℂ) (pc : ℕ) :
    rowResult {s with pc := pc} v old = rowResult s v old := by cases s; rfl

def accumulatedValue (memory : ℕ → ℝ) (source destination : ℕ) (α : ℂ) (i : ℕ) : ℂ :=
  complexWord memory destination i + α * complexWord memory source i

def accumulatedWord (memory : ℕ → ℝ) (source destination : ℕ) (α : ℂ) (a : ℕ) : ℝ :=
  if a % 2 = 0 then (accumulatedValue memory source destination α (a / 2)).re
  else (accumulatedValue memory source destination α (a / 2)).im

theorem accumulatedWord_even (memory : ℕ → ℝ) (source destination : ℕ) (α : ℂ) (j : ℕ) :
    accumulatedWord memory source destination α (2 * j) =
      (accumulatedValue memory source destination α j).re := by
  have hDiv : 2 * j / 2 = j := by omega
  have hMod : 2 * j % 2 = 0 := by omega
  simp [accumulatedWord, hDiv, hMod]

theorem accumulatedWord_odd (memory : ℕ → ℝ) (source destination : ℕ) (α : ℂ) (j : ℕ) :
    accumulatedWord memory source destination α (2 * j + 1) =
      (accumulatedValue memory source destination α j).im := by
  have hDiv : (2 * j + 1) / 2 = j := by omega
  have hMod : (2 * j + 1) % 2 = 1 := by omega
  simp [accumulatedWord, hDiv, hMod]

structure AccumulateInv (source destination : ℕ) (memory : ℕ → ℝ) (α : ℂ)
    (j : ℕ) (s : MachineState) : Prop where
  sourcePointer : s.indices 3 = source + 2 * j
  destinationPointer : s.indices 5 = destination + 2 * j
  scalar : inputValue s = α
  words : s.memory = memoryBlockWrite memory destination (2 * j)
    (accumulatedWord memory source destination α)

theorem accumulate_loop (count source destination : ℕ) (memory : ℕ → ℝ) (α : ℂ)
    (hSeparate : destination + 2 * count ≤ source ∨ source + 2 * count ≤ destination)
    (s : MachineState) (hpc : s.pc = 4) (hZero : s.indices 1 = 0)
    (hCount : s.indices 0 = count) (hOne : s.indices 2 = 1)
    (hInv : AccumulateInv source destination memory α 0 s) :
    ∃ t final, execute accumulateProgram t s = some final ∧ final.pc = 26 ∧
      final.memory = memoryBlockWrite memory destination (2 * count)
        (accumulatedWord memory source destination α) ∧ t ≤ 22 * count + 1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j < count → a.pc = 4 → a.indices 1 = j →
      a.indices 0 = count → a.indices 2 = 1 → AccumulateInv source destination memory α j a →
      ∃ (t : ℕ) (b : MachineState), execute accumulateProgram t {a with pc := 5} = some b ∧
        t ≤ 20 ∧ b.pc = 25 ∧ b.indices 1 = j ∧ b.indices 0 = count ∧ b.indices 2 = 1 ∧
        AccumulateInv source destination memory α (j + 1) (countedLoopBump b 1 2 4) := by
    intro j a hj hpa hca hna hoa ha
    have hSourceRe : a.memory (a.indices 3) = (complexWord memory source j).re := by
      rw [ha.sourcePointer, ha.words]
      exact memoryBlockWrite_outside memory destination (2 * j)
        (accumulatedWord memory source destination α) _ (by omega)
    have hSourceIm : a.memory (a.indices 3 + 1) = (complexWord memory source j).im := by
      rw [ha.sourcePointer, ha.words]
      exact memoryBlockWrite_outside memory destination (2 * j)
        (accumulatedWord memory source destination α) _ (by omega)
    have hOldRe : a.memory (a.indices 5) = (complexWord memory destination j).re := by
      rw [ha.destinationPointer, ha.words]
      exact memoryBlockWrite_outside memory destination (2 * j)
        (accumulatedWord memory source destination α) _ (Or.inr (by omega))
    have hOldIm : a.memory (a.indices 5 + 1) = (complexWord memory destination j).im := by
      rw [ha.destinationPointer, ha.words]
      exact memoryBlockWrite_outside memory destination (2 * j)
        (accumulatedWord memory source destination α) _ (Or.inr (by omega))
    let b := rowResult a (complexWord memory source j) (complexWord memory destination j)
    have he : execute accumulateProgram 20 {a with pc := 5} = some b := by
      simpa only [rowResult_pc_update] using rowResult_execute {a with pc := 5} _ _ rfl hoa
        hSourceRe hSourceIm hOldRe hOldIm
    have hf := rowResult_frames a (complexWord memory source j) (complexWord memory destination j)
    have hIndex (i : ℕ) (hi3 : i ≠ 3) (hi5 : i ≠ 5) : b.indices i = a.indices i :=
      hf.2.2.2.1 i hi3 hi5
    refine ⟨20, b, he, le_rfl, rfl, (hIndex 1 (by omega) (by omega)).trans hca,
      (hIndex 0 (by omega) (by omega)).trans hna, (hIndex 2 (by omega) (by omega)).trans hoa, ?_⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 3 = _
      rw [Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), hf.2.1, ha.sourcePointer]
      omega
    · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 5 = _
      rw [Function.update_of_ne (by decide : (5 : ℕ) ≠ 1), hf.2.2.1, ha.destinationPointer]
      omega
    · exact hf.2.2.2.2.trans ha.scalar
    · change b.memory = _
      dsimp only [b]
      rw [rowResult_memory, ha.scalar, ha.words, ha.destinationPointer,
        show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
        memoryBlockWrite_succ, memoryBlockWrite_succ, accumulatedWord_even, accumulatedWord_odd]
      simp only [accumulatedValue, Nat.add_assoc]
  obtain ⟨t, final, he, hp, hc, hn, ho, hi, ht⟩ :=
    countedLoop_execution accumulateProgram 1 0 2 4 5 25 26 count 20 (by omega) (by omega)
      rfl rfl (AccumulateInv source destination memory α) hBody count 0 s (by omega)
      hpc hZero hCount hOne hInv
  exact ⟨t, final, he, hp, hi.words, by omega⟩

def readyState (s : MachineState) (source destination : ℕ) : MachineState :=
  {s with pc := 4
          indices := Function.update (Function.update (Function.update
            (Function.update s.indices 1 0) 2 1) 3 source) 5 destination}

theorem setup_execute (s : MachineState) (source destination : ℕ) (hpc : s.pc = 0)
    (hSource : s.indices 16 = source) (hDestination : s.indices 17 = destination) :
    execute accumulateProgram 4 s = some (readyState s source destination) := by
  simp [execute, step, accumulateProgram, readyState, hpc, hSource, hDestination]

theorem accumulate_index_writes : programIndexWritesBelow accumulateProgram 6 := by
  unfold programIndexWritesBelow
  decide

theorem accumulate_keeps_count : programKeepsIndex accumulateProgram 0 := by
  unfold programKeepsIndex
  decide

theorem accumulate_real_writes : programRealWritesBelow accumulateProgram 7 := by
  unfold programRealWritesBelow
  decide

/-- The actual weighted shifted-array primitive. No point products, updated
coefficients, execution witness or memory oracle is supplied. -/
theorem accumulateProgram_correct (count source destination : ℕ) (α : ℂ) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = count) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination) (hScalar : inputValue s = α)
    (hSeparate : destination + 2 * count ≤ source ∨ source + 2 * count ≤ destination) :
    ∃ t final, execute accumulateProgram t s = some final ∧ Halted accumulateProgram final ∧
      final.pc = 26 ∧
      (∀ i < count, complexWord final.memory destination i =
        complexWord s.memory destination i + α * complexWord s.memory source i) ∧
      (∀ a, a < destination ∨ destination + 2 * count ≤ a → final.memory a = s.memory a) ∧
      final.indices 0 = count ∧ (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧ t ≤ 22 * count + 5 := by
  let ready := readyState s source destination
  have hi : AccumulateInv source destination s.memory α 0 ready := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [ready, readyState]
    · simp [ready, readyState]
    · simpa only [ready, readyState, inputValue] using hScalar
    · simp [ready, readyState, memoryBlockWrite_zero]
  obtain ⟨t, final, he, hp, hm, ht⟩ := accumulate_loop count source destination s.memory α hSeparate
    ready rfl (by simp [ready, readyState]) (by simpa [ready, readyState] using hCount)
    (by simp [ready, readyState]) hi
  have heFull : execute accumulateProgram (4 + t) s = some final := by
    rw [execute_add, setup_execute s source destination hpc hSource hDestination, Option.bind_some]
    exact he
  refine ⟨4 + t, final, heFull, by simp [Halted, hp, accumulateProgram], hp, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    apply Complex.ext
    · change final.memory (destination + 2 * i) = _
      rw [hm, memoryBlockWrite_inside s.memory destination (2 * count)
        (accumulatedWord s.memory source destination α) (2 * i) (by omega), accumulatedWord_even]
      rfl
    · change final.memory (destination + 2 * i + 1) = _
      rw [hm, show destination + 2 * i + 1 = destination + (2 * i + 1) by omega,
        memoryBlockWrite_inside s.memory destination (2 * count)
        (accumulatedWord s.memory source destination α) (2 * i + 1) (by omega), accumulatedWord_odd]
      rfl
  · intro a ha
    rw [hm]
    exact memoryBlockWrite_outside s.memory destination (2 * count)
      (accumulatedWord s.memory source destination α) a ha
  · exact (execute_keeps_index accumulateProgram 0 (4 + t) s final accumulate_keeps_count heFull).trans hCount
  · exact execute_keeps_large_indices accumulateProgram 6 (4 + t) s final accumulate_index_writes heFull
  · exact execute_keeps_large_reals accumulateProgram 7 (4 + t) s final accumulate_real_writes heFull

theorem accumulateProgram_in_caller (before after : Program) (stop : Instruction)
    (count source destination : ℕ) (α : ℂ) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = count) (hSource : s.indices 16 = source)
    (hDestination : s.indices 17 = destination) (hScalar : inputValue s = α)
    (hSeparate : destination + 2 * count ≤ source ∨ source + 2 * count ≤ destination) :
    ∃ t final, execute (embedProgram before accumulateProgram after stop) t s = some final ∧
      (embedProgram before accumulateProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 26 ∧
      (∀ i < count, complexWord final.memory destination i =
        complexWord s.memory destination i + α * complexWord s.memory source i) ∧
      (∀ a, a < destination ∨ destination + 2 * count ≤ a → final.memory a = s.memory a) ∧
      final.indices 0 = count ∧ (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 7 ≤ r → final.registers r = s.registers r) ∧ t ≤ 22 * count + 5 := by
  let initial : MachineState := {s with pc := 0}
  obtain ⟨t, final, he, hh, hp, hWords, hOutside, hN, hIndices, hRegisters, ht⟩ :=
    accumulateProgram_correct count source destination α initial rfl hCount hSource
      hDestination hScalar hSeparate
  have hStart : relocateState before.length initial = s := by
    cases s
    simp_all only [initial, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length final, ?_, ?_, ?_, hWords, hOutside, hN, hIndices, hRegisters, ht⟩
  · have h := embedProgram_execute before accumulateProgram after stop t initial final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before accumulateProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAToomWeightedAccumulate
