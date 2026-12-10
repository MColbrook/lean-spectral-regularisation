module

public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLAMemoryZero

open DeterministicSpectralRegularisation

/-- Ordinary zero initialization. Input0=count,16=destination; no initialized
source array, allocation operation or memory-fill opcode is assumed. -/
def zeroProgram : Program := [
  .indexLiteral 1 0 1,
  .indexLiteral 2 1 2,
  .indexAdd 3 16 1 3,
  .literal 0 0 4,
  .indexBranchLT 1 0 5 8,
  .write 3 0 6,
  .indexAdd 3 3 2 7,
  .indexAdd 1 1 2 4,
  .halt]

theorem zeroProgram_length : zeroProgram.length = 9 := by rfl

def clearedWord (s : MachineState) : MachineState :=
  {s with
    pc := 7
    indices := Function.update s.indices 3 (s.indices 3 + 1)
    memory := Function.update s.memory (s.indices 3) 0}

theorem clearedWord_execute (s : MachineState) (hpc : s.pc = 5)
    (hOne : s.indices 2 = 1) (hZero : s.registers 0 = 0) :
    execute zeroProgram 2 s = some (clearedWord s) := by
  simp [execute, step, zeroProgram, hpc, hOne, hZero, clearedWord]

structure ZeroData (initial : MachineState) (base j : ℕ)
    (memory : ℕ → ℝ) (indices : ℕ → ℕ) (registers : ℕ → ℝ) : Prop where
  pointer : indices 3 = base + j
  words : memory = memoryBlockWrite initial.memory base j (fun _ => 0)
  indicesFrame : ∀ i, i ≠ 1 → i ≠ 2 → i ≠ 3 → indices i = initial.indices i
  registersFrame : ∀ i, 1 ≤ i → registers i = initial.registers i
  zero : registers 0 = 0

abbrev ZeroInv (initial : MachineState) (base j : ℕ) (s : MachineState) : Prop :=
  ZeroData initial base j s.memory s.indices s.registers

theorem zeroInvariant_next (initial s : MachineState) (base j : ℕ)
    (h : ZeroInv initial base j s) :
    ZeroInv initial base (j + 1) (countedLoopBump (clearedWord s) 1 2 4) := by
  constructor
  · change Function.update (Function.update s.indices 3 (s.indices 3 + 1)) 1
      ((clearedWord s).indices 1 + (clearedWord s).indices 2) 3 = _
    simp [h.pointer, Nat.add_assoc]
  · change Function.update s.memory (s.indices 3) 0 = _
    rw [h.pointer, h.words, memoryBlockWrite_succ]
  · intro i hi1 hi2 hi3
    change Function.update (clearedWord s).indices 1 _ i = _
    rw [Function.update_of_ne hi1]
    change Function.update s.indices 3 (s.indices 3 + 1) i = _
    rw [Function.update_of_ne hi3]
    exact h.indicesFrame i hi1 hi2 hi3
  · exact h.registersFrame
  · exact h.zero

theorem zero_loop (initial s : MachineState) (base count : ℕ)
    (hpc : s.pc = 4) (hCounter : s.indices 1 = 0) (hCount : s.indices 0 = count)
    (hOne : s.indices 2 = 1) (hInv : ZeroInv initial base 0 s) :
    ∃ t final, execute zeroProgram t s = some final ∧ final.pc = 8 ∧
      ZeroInv initial base count final ∧ t ≤ 4 * count + 1 := by
  have hBody : ∀ (j : ℕ) (state : MachineState), j < count → state.pc = 4 →
      state.indices 1 = j → state.indices 0 = count → state.indices 2 = 1 →
      ZeroInv initial base j state →
      ∃ (t : ℕ) (next : MachineState), execute zeroProgram t {state with pc := 5} = some next ∧
        t ≤ 2 ∧ zeroProgram[next.pc]? = some (.indexAdd 1 1 2 4) ∧
        next.indices 1 = j ∧ next.indices 0 = count ∧ next.indices 2 = 1 ∧
        ZeroInv initial base (j + 1) (countedLoopBump next 1 2 4) := by
    intro j state hj hp hc hn ho h
    refine ⟨2, clearedWord {state with pc := 5}, clearedWord_execute _ rfl ho h.zero,
      by omega, rfl, ?_, ?_, ?_, zeroInvariant_next initial {state with pc := 5} base j h⟩
    · simpa [clearedWord] using hc
    · simpa [clearedWord] using hn
    · simpa [clearedWord] using ho
  obtain ⟨t, final, he, hp, hc, hn, ho, hi, ht⟩ := countedLoop_execution_at zeroProgram
    1 0 2 4 5 8 count 2 (by omega) (by omega) rfl (ZeroInv initial base) hBody
    count 0 s (by omega) hpc hCounter hCount hOne hInv
  exact ⟨t, final, he, hp, hi, by omega⟩

def ready (s : MachineState) : MachineState :=
  {s with
    pc := 4
    indices := Function.update (Function.update (Function.update s.indices 1 0) 2 1) 3 (s.indices 16)
    registers := Function.update s.registers 0 0}

theorem setup_execute (s : MachineState) (hpc : s.pc = 0) :
    execute zeroProgram 4 s = some (ready s) := by
  simp [execute, step, zeroProgram, hpc, ready]

/-- Every word is actually stored, including arbitrary previous memory. The
last failed guard and all setup instructions are included; count0 is valid. -/
theorem zeroProgram_correct (count base : ℕ) (initial : MachineState)
    (hpc : initial.pc = 0) (hCount : initial.indices 0 = count) (hBase : initial.indices 16 = base) :
    ∃ t final, execute zeroProgram t initial = some final ∧ Halted zeroProgram final ∧ final.pc = 8 ∧
      t ≤ 4 * count + 5 ∧ (∀ j < count, final.memory (base + j) = 0) ∧
      (∀ a, a < base ∨ base + count ≤ a → final.memory a = initial.memory a) ∧
      final.indices 0 = count ∧ final.indices 3 = base + count ∧
      (∀ i, 4 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  have hInv0 : ZeroInv initial base 0 (ready initial) := by
    constructor
    · simp [ready, hBase]
    · simp [ready, memoryBlockWrite_zero]
    · intro i hi1 hi2 hi3
      simp [ready, hi1, hi2, hi3]
    · intro i hi
      simp [ready, Function.update_of_ne (by omega : i ≠ 0)]
    · simp [ready]
  obtain ⟨t, final, he, hp, hi, ht⟩ := zero_loop initial (ready initial) base count rfl
    (by simp [ready]) (by simpa [ready] using hCount) (by simp [ready]) hInv0
  refine ⟨4 + t, final, ?_, ?_, hp, by omega, ?_, ?_, ?_, hi.pointer, ?_, hi.registersFrame⟩
  · rw [execute_add, setup_execute initial hpc, Option.bind_some]
    exact he
  · change zeroProgram[final.pc]? = some .halt
    rw [hp]
    rfl
  · intro j hj
    rw [hi.words, memoryBlockWrite_inside _ _ _ _ j hj]
  · intro a ha
    rw [hi.words, memoryBlockWrite_outside _ _ _ _ a ha]
  · exact (hi.indicesFrame 0 (by decide) (by decide) (by decide)).trans hCount
  · intro i hI
    exact hi.indicesFrame i (by omega) (by omega) (by omega)

theorem zeroProgram_in_caller (before after : Program) (stop : Instruction)
    (count base : ℕ) (initial : MachineState) (hpc : initial.pc = before.length)
    (hCount : initial.indices 0 = count) (hBase : initial.indices 16 = base) :
    ∃ t final, execute (embedProgram before zeroProgram after stop) t initial = some final ∧
      (embedProgram before zeroProgram after stop)[final.pc]? = some stop ∧ final.pc = before.length + 8 ∧
      t ≤ 4 * count + 5 ∧ (∀ j < count, final.memory (base + j) = 0) ∧
      (∀ a, a < base ∨ base + count ≤ a → final.memory a = initial.memory a) ∧
      final.indices 0 = count ∧ final.indices 3 = base + count ∧
      (∀ i, 4 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, hp, ht, hz, hm, h0, h3, hi, hr⟩ := zeroProgram_correct count base start rfl hCount hBase
  have hStart : relocateState before.length start = initial := by
    cases initial
    simp_all only [start, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht, hz, hm, h0, h3, hi, hr⟩
  · have h := embedProgram_execute before zeroProgram after stop t start result he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before zeroProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

end NLAMemoryZero
