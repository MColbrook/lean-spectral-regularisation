module

/- Actual zero initialization of a variable-length ordinary real-word array. -/
public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLAZeroWordArray

open DeterministicSpectralRegularisation NLARealRegisterFrames

def zeroProgram : Program := [
  .literal 0 0 1,
  .indexLiteral 1 0 2,
  .indexLiteral 2 1 3,
  .indexAdd 3 16 1 4,
  .indexBranchLT 1 0 5 8,
  .write 3 0 6,
  .indexAdd 3 3 2 7,
  .indexAdd 1 1 2 4,
  .halt]

theorem zeroProgram_length : zeroProgram.length = 9 := by decide

def zeroRow (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update s.indices 3 (s.indices 3 + 1)
    memory := Function.update s.memory (s.indices 3) 0}

theorem zeroRow_execute (s : MachineState) (hpc : s.pc = 5)
    (hOne : s.indices 2 = 1) (hZero : s.registers 0 = 0) :
    execute zeroProgram 2 s = some (zeroRow s) := by
  simp [execute, step, zeroProgram, zeroRow, hpc, hOne, hZero]

structure ZeroInv (base : ℕ) (memory : ℕ → ℝ) (j : ℕ) (s : MachineState) : Prop where
  pointer : s.indices 3 = base + j
  zero : s.registers 0 = 0
  words : s.memory = memoryBlockWrite memory base j (fun _ => 0)

theorem zero_loop (count base : ℕ) (memory : ℕ → ℝ) (s : MachineState)
    (hpc : s.pc = 4) (hCounter : s.indices 1 = 0)
    (hCount : s.indices 0 = count) (hOne : s.indices 2 = 1)
    (hInv : ZeroInv base memory 0 s) :
    ∃ steps final, execute zeroProgram steps s = some final ∧ final.pc = 8 ∧
      final.memory = memoryBlockWrite memory base count (fun _ => 0) ∧ steps ≤ 4 * count + 1 := by
  have hBody : ∀ (j : ℕ) (a : MachineState), j < count → a.pc = 4 → a.indices 1 = j →
      a.indices 0 = count → a.indices 2 = 1 → ZeroInv base memory j a →
      ∃ (t : ℕ) (b : MachineState), execute zeroProgram t {a with pc := 5} = some b ∧
        t ≤ 2 ∧ b.pc = 7 ∧ b.indices 1 = j ∧ b.indices 0 = count ∧ b.indices 2 = 1 ∧
        ZeroInv base memory (j + 1) (countedLoopBump b 1 2 4) := by
    intro j a hj hp hc hn ho ha
    let b := zeroRow a
    refine ⟨2, b, ?_, le_rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [b, zeroRow] using zeroRow_execute {a with pc := 5} rfl ho ha.zero
    · simpa [b, zeroRow] using hc
    · simpa [b, zeroRow] using hn
    · simpa [b, zeroRow] using ho
    · refine ⟨?_, ha.zero, ?_⟩
      · change Function.update b.indices 1 (b.indices 1 + b.indices 2) 3 = base + (j + 1)
        simp [b, zeroRow, ha.pointer, Nat.add_assoc]
      · change Function.update a.memory (a.indices 3) 0 = _
        rw [ha.words, ha.pointer, memoryBlockWrite_succ]
  obtain ⟨steps, final, he, hp, hc, hn, ho, hi, ht⟩ :=
    countedLoop_execution zeroProgram 1 0 2 4 5 7 8 count 2 (by omega) (by omega)
      rfl rfl (ZeroInv base memory) hBody count 0 s (by omega) hpc hCounter hCount hOne hInv
  exact ⟨steps, final, he, hp, hi.words, by omega⟩

def readyZero (s : MachineState) (base : ℕ) : MachineState :=
  {s with
    pc := 4
    registers := Function.update s.registers 0 0
    indices := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 base}

theorem readyZero_execute (s : MachineState) (base : ℕ) (hpc : s.pc = 0)
    (hBase : s.indices 16 = base) : execute zeroProgram 4 s = some (readyZero s base) := by
  simp [execute, step, zeroProgram, readyZero, hpc, hBase]

theorem zero_index_writes : programIndexWritesBelow zeroProgram 4 := by
  unfold programIndexWritesBelow
  decide

theorem zero_keeps_count : programKeepsIndex zeroProgram 0 := by
  unfold programKeepsIndex
  decide

theorem zero_real_writes : programRealWritesBelow zeroProgram 1 := by
  unfold programRealWritesBelow
  decide

theorem zeroProgram_correct (count base : ℕ) (s : MachineState) (hpc : s.pc = 0)
    (hCount : s.indices 0 = count) (hBase : s.indices 16 = base) :
    ∃ steps final, execute zeroProgram steps s = some final ∧ Halted zeroProgram final ∧
      final.pc = 8 ∧ (∀ i < count, final.memory (base + i) = 0) ∧
      (∀ address, address < base ∨ base + count ≤ address → final.memory address = s.memory address) ∧
      final.indices 0 = count ∧ (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 4 * count + 5 := by
  let ready := readyZero s base
  have hi : ZeroInv base s.memory 0 ready := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ready, readyZero, memoryBlockWrite_zero]
  obtain ⟨t, final, he, hp, hm, ht⟩ := zero_loop count base s.memory ready rfl
    (by simp [ready, readyZero]) (by simpa [ready, readyZero] using hCount)
    (by simp [ready, readyZero]) hi
  have hFull : execute zeroProgram (4 + t) s = some final := by
    rw [execute_add, readyZero_execute s base hpc hBase, Option.bind_some]
    exact he
  refine ⟨4 + t, final, hFull, by simp [Halted, hp, zeroProgram], hp, ?_, ?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    rw [hm, memoryBlockWrite_inside s.memory base count (fun _ => 0) i hi]
  · intro address hA
    rw [hm]
    exact memoryBlockWrite_outside s.memory base count (fun _ => 0) address hA
  · exact (execute_keeps_index zeroProgram 0 (4 + t) s final zero_keeps_count hFull).trans hCount
  · exact execute_keeps_large_indices zeroProgram 4 (4 + t) s final zero_index_writes hFull
  · exact execute_keeps_large_reals zeroProgram 1 (4 + t) s final zero_real_writes hFull

theorem zeroProgram_in_caller (before after : Program) (stop : Instruction)
    (count base : ℕ) (s : MachineState) (hpc : s.pc = before.length)
    (hCount : s.indices 0 = count) (hBase : s.indices 16 = base) :
    ∃ steps final, execute (embedProgram before zeroProgram after stop) steps s = some final ∧
      (embedProgram before zeroProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 8 ∧ (∀ i < count, final.memory (base + i) = 0) ∧
      (∀ address, address < base ∨ base + count ≤ address → final.memory address = s.memory address) ∧
      final.indices 0 = count ∧ (∀ r, 4 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 1 ≤ r → final.registers r = s.registers r) ∧ steps ≤ 4 * count + 5 := by
  let source : MachineState := {s with pc := 0}
  obtain ⟨steps, final, he, hh, hp, hw, hf, hn, hi, hr, ht⟩ :=
    zeroProgram_correct count base source rfl hCount hBase
  have hStart : relocateState before.length source = s := by
    cases s
    simp_all only [source, relocateState, Nat.add_zero]
  refine ⟨steps, relocateState before.length final, ?_, ?_, ?_, hw, hf, hn, hi, hr, ht⟩
  · have h := embedProgram_execute before zeroProgram after stop steps source final he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before zeroProgram after stop final hh
  · change before.length + final.pc = _
    rw [hp]

end NLAZeroWordArray
