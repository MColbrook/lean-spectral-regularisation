module

public import SpectralRegularisation

@[expose] public section

noncomputable section

namespace NLAMatrixBlockGather

open DeterministicSpectralRegularisation

/-- Copy an m-by-m row-major complex block, given its first word and parent
row stride n. Input indices0=m,16=source,17=destination,20=n. No block-address
or gather instruction is added to the machine. -/
def blockGatherProgram : Program := [
  .indexLiteral 2 1 1,
  .indexLiteral 4 2 2,
  .indexLiteral 1 0 3,
  .indexMul 8 0 4 4,
  .indexSub 6 20 0 5,
  .indexMul 6 6 4 6,
  .indexLiteral 7 0 7,
  .indexAdd 3 16 7 8,
  .indexAdd 5 17 7 9,
  .indexBranchLT 1 0 10 19,
  .indexLiteral 7 0 11,
  .indexBranchLT 7 8 12 17,
  .read 0 3 13,
  .write 5 0 14,
  .indexAdd 3 3 2 15,
  .indexAdd 5 5 2 16,
  .indexAdd 7 7 2 11,
  .indexAdd 3 3 6 18,
  .indexAdd 1 1 2 9,
  .halt]

theorem blockGatherProgram_length : blockGatherProgram.length = 20 := by rfl

def copiedWord (s : MachineState) : MachineState :=
  {s with
    pc := 16
    indices := Function.update (Function.update s.indices 3 (s.indices 3 + 1)) 5 (s.indices 5 + 1)
    registers := Function.update s.registers 0 (s.memory (s.indices 3))
    memory := Function.update s.memory (s.indices 5) (s.memory (s.indices 3))}

theorem copiedWord_execute (s : MachineState) (hpc : s.pc = 12) (hOne : s.indices 2 = 1) :
    execute blockGatherProgram 4 s = some (copiedWord s) := by
  simp [execute, step, blockGatherProgram, hpc, hOne, copiedWord]

structure WordData (initial : MachineState) (source destination j : ℕ)
    (memory : ℕ → ℝ) (indices : ℕ → ℕ) (registers : ℕ → ℝ) : Prop where
  sourcePointer : indices 3 = source + j
  destinationPointer : indices 5 = destination + j
  words : memory = memoryBlockWrite initial.memory destination j (fun i => initial.memory (source + i))
  indicesFrame : ∀ i, i ≠ 3 → i ≠ 5 → i ≠ 7 → indices i = initial.indices i
  realsFrame : ∀ i, 1 ≤ i → registers i = initial.registers i

abbrev WordInv (initial : MachineState) (source destination j : ℕ) (s : MachineState) : Prop :=
  WordData initial source destination j s.memory s.indices s.registers

theorem word_read (initial s : MachineState) (source destination width j : ℕ)
    (h : WordInv initial source destination j s) (hj : j < width)
    (hSeparate : destination + width ≤ source ∨ source + width ≤ destination) :
    s.memory (s.indices 3) = initial.memory (source + j) := by
  rw [h.sourcePointer, h.words, memoryBlockWrite_outside]
  omega

theorem wordInvariant_next (initial s : MachineState) (source destination width j : ℕ)
    (h : WordInv initial source destination j s) (hj : j < width)
    (hOne : s.indices 2 = 1)
    (hSeparate : destination + width ≤ source ∨ source + width ≤ destination) :
    WordInv initial source destination (j + 1) (countedLoopBump (copiedWord s) 7 2 11) := by
  have hRead := word_read initial s source destination width j h hj hSeparate
  constructor
  · change Function.update (Function.update
      (Function.update s.indices 3 (s.indices 3 + 1)) 5 (s.indices 5 + 1)) 7
      ((copiedWord s).indices 7 + (copiedWord s).indices 2) 3 = source + (j + 1)
    simp [h.sourcePointer, Nat.add_assoc]
  · change Function.update (Function.update
      (Function.update s.indices 3 (s.indices 3 + 1)) 5 (s.indices 5 + 1)) 7
      ((copiedWord s).indices 7 + (copiedWord s).indices 2) 5 = destination + (j + 1)
    simp [h.destinationPointer, Nat.add_assoc]
  · change Function.update s.memory (s.indices 5) (s.memory (s.indices 3)) = _
    rw [h.destinationPointer, hRead, h.words, memoryBlockWrite_succ]
  · intro i hi3 hi5 hi7
    change Function.update (copiedWord s).indices 7 _ i = _
    rw [Function.update_of_ne hi7]
    change Function.update (Function.update s.indices 3 (s.indices 3 + 1)) 5 (s.indices 5 + 1) i = _
    rw [Function.update_of_ne hi5, Function.update_of_ne hi3]
    exact h.indicesFrame i hi3 hi5 hi7
  · intro i hi
    change Function.update s.registers 0 (s.memory (s.indices 3)) i = _
    rw [Function.update_of_ne (by omega : i ≠ 0)]
    exact h.realsFrame i hi

/-- Actual inner word copy, including reads/writes, pointer/counter updates
and the terminating failed guard. No memory-copy result is supplied. -/
theorem word_loop (initial : MachineState) (source destination width : ℕ)
    (hSeparate : destination + width ≤ source ∨ source + width ≤ destination)
    (s : MachineState) (hpc : s.pc = 11) (hCounter : s.indices 7 = 0)
    (hWidth : s.indices 8 = width) (hOne : s.indices 2 = 1)
    (hInv : WordInv initial source destination 0 s) :
    ∃ t final, execute blockGatherProgram t s = some final ∧ final.pc = 17 ∧
      WordInv initial source destination width final ∧ t ≤ 6 * width + 1 := by
  have hBody : ∀ (j : ℕ) (state : MachineState), j < width → state.pc = 11 →
      state.indices 7 = j → state.indices 8 = width → state.indices 2 = 1 →
      WordInv initial source destination j state →
      ∃ (t : ℕ) (next : MachineState),
        execute blockGatherProgram t {state with pc := 12} = some next ∧ t ≤ 4 ∧
        blockGatherProgram[next.pc]? = some (.indexAdd 7 7 2 11) ∧
        next.indices 7 = j ∧ next.indices 8 = width ∧ next.indices 2 = 1 ∧
        WordInv initial source destination (j + 1) (countedLoopBump next 7 2 11) := by
    intro j state hj hp hc hw ho h
    refine ⟨4, copiedWord {state with pc := 12}, copiedWord_execute _ rfl ho, by omega,
      rfl, ?_, ?_, ?_, ?_⟩
    · simpa [copiedWord] using hc
    · simpa [copiedWord] using hw
    · simpa [copiedWord] using ho
    · exact wordInvariant_next initial {state with pc := 12} source destination width j h hj ho hSeparate
  obtain ⟨t, final, he, hp, hc, hw, ho, hi, ht⟩ := countedLoop_execution_at blockGatherProgram
    7 8 2 11 12 17 width 4 (by omega) (by omega) rfl
    (WordInv initial source destination) hBody width 0 s (by omega) hpc hCounter hWidth hOne hInv
  exact ⟨t, final, he, hp, hi, by omega⟩

def copiedRows (memory : ℕ → ℝ) (source destination stride width : ℕ) : ℕ → (ℕ → ℝ)
  | 0 => memory
  | r + 1 => memoryBlockWrite (copiedRows memory source destination stride width r)
      (destination + width * r) width (fun j => memory (source + stride * r + j))

theorem copiedRows_outside (memory : ℕ → ℝ) (source destination stride width rows a : ℕ)
    (h : a < destination ∨ destination + width * rows ≤ a) :
    copiedRows memory source destination stride width rows a = memory a := by
  induction rows with
  | zero => rfl
  | succ rows ih =>
    simp only [copiedRows]
    rw [memoryBlockWrite_outside _ _ _ _ a (by simp only [Nat.mul_add, Nat.mul_one] at h; omega)]
    exact ih (by simp only [Nat.mul_add, Nat.mul_one] at h; omega)

theorem copiedRows_value (memory : ℕ → ℝ) (source destination stride width rows r j : ℕ)
    (hR : r < rows) (hJ : j < width) :
    copiedRows memory source destination stride width rows (destination + width * r + j) =
      memory (source + stride * r + j) := by
  induction rows with
  | zero => omega
  | succ rows ih =>
    simp only [copiedRows]
    by_cases hEarly : r < rows
    · rw [memoryBlockWrite_outside _ _ _ _ _ (Or.inl (by nlinarith))]
      exact ih hEarly
    · have hEq : r = rows := by omega
      subst r
      exact memoryBlockWrite_inside _ _ _ _ j hJ

theorem memoryBlockWrite_values_congr (memory : ℕ → ℝ) (start count : ℕ) (f g : ℕ → ℝ)
    (h : ∀ j < count, f j = g j) :
    memoryBlockWrite memory start count f = memoryBlockWrite memory start count g := by
  funext a
  by_cases ha : start ≤ a ∧ a < start + count
  · simp only [memoryBlockWrite, ha, if_true]
    exact h (a - start) (by omega)
  · simp [memoryBlockWrite, ha]

theorem row_separate (m n source destination r : ℕ) (hNm : m ≤ n) (hR : r < m)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination) :
    (destination + 2 * m * r) + 2 * m ≤ source + 2 * n * r ∨
      (source + 2 * n * r) + 2 * m ≤ destination + 2 * m * r := by
  rcases hSeparate with hLeft | hRight
  · left
    have hMul := Nat.mul_le_mul_left (2 * m) (by omega : r + 1 ≤ m)
    nlinarith
  · right
    have hMul := Nat.mul_le_mul_left (2 * n) (by omega : r + 1 ≤ m)
    nlinarith

theorem copiedRows_source (memory : ℕ → ℝ) (m n source destination r j : ℕ)
    (hNm : m ≤ n) (hR : r < m) (hJ : j < 2 * m)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination) :
    copiedRows memory source destination (2 * n) (2 * m) r (source + 2 * n * r + j) =
      memory (source + 2 * n * r + j) := by
  apply copiedRows_outside
  rcases hSeparate with hLeft | hRight
  · right
    have hMul := Nat.mul_le_mul_left (2 * m) (by omega : r ≤ m)
    nlinarith
  · left
    have hMul := Nat.mul_le_mul_left (2 * n) (by omega : r + 1 ≤ m)
    nlinarith

structure RowData (initial : MachineState) (m n source destination r : ℕ)
    (memory : ℕ → ℝ) (indices : ℕ → ℕ) (registers : ℕ → ℝ) : Prop where
  sourcePointer : indices 3 = source + 2 * n * r
  destinationPointer : indices 5 = destination + 2 * m * r
  words : memory = copiedRows initial.memory source destination (2 * n) (2 * m) r
  count : indices 0 = m
  wordCount : indices 8 = 2 * m
  one : indices 2 = 1
  gap : indices 6 = 2 * (n - m)
  highIndices : ∀ i, 9 ≤ i → indices i = initial.indices i
  reals : ∀ i, 1 ≤ i → registers i = initial.registers i

abbrev RowInv (initial : MachineState) (m n source destination r : ℕ) (s : MachineState) : Prop :=
  RowData initial m n source destination r s.memory s.indices s.registers

def resetWords (s : MachineState) : MachineState :=
  {s with pc := 11, indices := Function.update s.indices 7 0}

def advanceRow (s : MachineState) : MachineState :=
  {s with pc := 18, indices := Function.update s.indices 3 (s.indices 3 + s.indices 6)}

theorem resetWords_execute (s : MachineState) (hpc : s.pc = 10) :
    execute blockGatherProgram 1 s = some (resetWords s) := by
  simp [execute, step, blockGatherProgram, hpc, resetWords]

theorem advanceRow_execute (s : MachineState) (hpc : s.pc = 17) :
    execute blockGatherProgram 1 s = some (advanceRow s) := by
  simp [execute, step, blockGatherProgram, hpc, advanceRow]

theorem rowInvariant_next (initial s final : MachineState) (m n source destination r : ℕ)
    (hNm : m ≤ n) (hR : r < m)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination)
    (h : RowInv initial m n source destination r s)
    (hCopied : WordInv (resetWords s) (source + 2 * n * r)
      (destination + 2 * m * r) (2 * m) final) :
    RowInv initial m n source destination (r + 1) (countedLoopBump (advanceRow final) 1 2 9) := by
  have hi (i : ℕ) (h3 : i ≠ 3) (h5 : i ≠ 5) (h7 : i ≠ 7) : final.indices i = s.indices i := by
    simpa [resetWords, Function.update_of_ne h7] using hCopied.indicesFrame i h3 h5 h7
  constructor
  · change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) 3 = _
    simp only [Function.update_of_ne (by decide : (3 : ℕ) ≠ 1), Function.update_self]
    rw [hCopied.sourcePointer, hi 6 (by decide) (by decide) (by decide), h.gap]
    have hSub : n - m + m = n := Nat.sub_add_cancel hNm
    nlinarith
  · change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) 5 = _
    simp only [Function.update_of_ne (by decide : (5 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (5 : ℕ) ≠ 3)]
    rw [hCopied.destinationPointer]
    ring
  · change final.memory = copiedRows initial.memory source destination (2 * n) (2 * m) (r + 1)
    rw [hCopied.words]
    change memoryBlockWrite s.memory (destination + 2 * m * r) (2 * m)
      (fun j => s.memory (source + 2 * n * r + j)) = _
    rw [h.words]
    apply memoryBlockWrite_values_congr
    intro j hj
    exact copiedRows_source initial.memory m n source destination r j hNm hR hj hSeparate
  · change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) 0 = m
    simp only [Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3)]
    exact (hi 0 (by decide) (by decide) (by decide)).trans h.count
  · change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) 8 = 2 * m
    simp only [Function.update_of_ne (by decide : (8 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (8 : ℕ) ≠ 3)]
    exact (hi 8 (by decide) (by decide) (by decide)).trans h.wordCount
  · change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) 2 = 1
    simp only [Function.update_of_ne (by decide : (2 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3)]
    exact (hi 2 (by decide) (by decide) (by decide)).trans h.one
  · change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) 6 = 2 * (n - m)
    simp only [Function.update_of_ne (by decide : (6 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 3)]
    exact (hi 6 (by decide) (by decide) (by decide)).trans h.gap
  · intro i hI
    change Function.update (Function.update final.indices 3 (final.indices 3 + final.indices 6)) 1 (final.indices 1 + final.indices 2) i = initial.indices i
    rw [Function.update_of_ne (by omega : i ≠ 1), Function.update_of_ne (by omega : i ≠ 3),
      hi i (by omega) (by omega) (by omega), h.highIndices i hI]
  · intro i hI
    exact (hCopied.realsFrame i hI).trans (h.reals i hI)

/-- One actual row: reset inner count, execute every word copy, then advance
over the parent-row gap. The outer-loop increment is left fetched. -/
theorem row_body (initial s : MachineState) (m n source destination r : ℕ)
    (hNm : m ≤ n) (hR : r < m)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination)
    (hpc : s.pc = 10) (hCounter : s.indices 1 = r)
    (h : RowInv initial m n source destination r s) :
    ∃ t final, execute blockGatherProgram t s = some final ∧ t ≤ 12 * m + 3 ∧
      blockGatherProgram[final.pc]? = some (.indexAdd 1 1 2 9) ∧
      final.indices 1 = r ∧ final.indices 0 = m ∧ final.indices 2 = 1 ∧
      RowInv initial m n source destination (r + 1) (countedLoopBump final 1 2 9) := by
  let ready := resetWords s
  have hInv0 : WordInv ready (source + 2 * n * r) (destination + 2 * m * r) 0 ready := by
    constructor
    · simpa [ready, resetWords] using h.sourcePointer
    · simpa [ready, resetWords] using h.destinationPointer
    · simp [memoryBlockWrite_zero]
    · intro i h3 h5 h7; rfl
    · intro i hi; rfl
  obtain ⟨u, copied, he, hp, hc, ht⟩ := word_loop ready
    (source + 2 * n * r) (destination + 2 * m * r) (2 * m)
    (row_separate m n source destination r hNm hR hSeparate) ready rfl
    (by simp [ready, resetWords]) (by simpa [ready, resetWords] using h.wordCount)
    (by simpa [ready, resetWords] using h.one) hInv0
  have hSetup : execute blockGatherProgram 1 s = some ready := resetWords_execute s hpc
  have hLast := advanceRow_execute copied hp
  have hi (i : ℕ) (h3 : i ≠ 3) (h5 : i ≠ 5) (h7 : i ≠ 7) : copied.indices i = s.indices i := by
    simpa [ready, resetWords, Function.update_of_ne h7] using hc.indicesFrame i h3 h5 h7
  refine ⟨1 + u + 1, advanceRow copied, ?_, by omega, rfl, ?_, ?_, ?_, ?_⟩
  · rw [execute_add, execute_add, hSetup, Option.bind_some, he, Option.bind_some]
    exact hLast
  · change Function.update copied.indices 3 (copied.indices 3 + copied.indices 6) 1 = r
    rw [Function.update_of_ne (by decide : (1 : ℕ) ≠ 3), hi 1 (by decide) (by decide) (by decide), hCounter]
  · change Function.update copied.indices 3 (copied.indices 3 + copied.indices 6) 0 = m
    rw [Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), hi 0 (by decide) (by decide) (by decide), h.count]
  · change Function.update copied.indices 3 (copied.indices 3 + copied.indices 6) 2 = 1
    rw [Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), hi 2 (by decide) (by decide) (by decide), h.one]
  · exact rowInvariant_next initial s copied m n source destination r hNm hR hSeparate h hc

theorem rows_loop (initial s : MachineState) (m n source destination : ℕ)
    (hNm : m ≤ n)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination)
    (hpc : s.pc = 9) (hCounter : s.indices 1 = 0)
    (h : RowInv initial m n source destination 0 s) :
    ∃ t final, execute blockGatherProgram t s = some final ∧ final.pc = 19 ∧
      RowInv initial m n source destination m final ∧ t ≤ m * (12 * m + 5) + 1 := by
  have hBody : ∀ (r : ℕ) (state : MachineState), r < m → state.pc = 9 →
      state.indices 1 = r → state.indices 0 = m → state.indices 2 = 1 →
      RowInv initial m n source destination r state →
      ∃ (t : ℕ) (next : MachineState),
        execute blockGatherProgram t {state with pc := 10} = some next ∧ t ≤ 12 * m + 3 ∧
        blockGatherProgram[next.pc]? = some (.indexAdd 1 1 2 9) ∧
        next.indices 1 = r ∧ next.indices 0 = m ∧ next.indices 2 = 1 ∧
        RowInv initial m n source destination (r + 1) (countedLoopBump next 1 2 9) := by
    intro r state hr hp hc hw ho hInv
    exact row_body initial {state with pc := 10} m n source destination r hNm hr hSeparate rfl hc hInv
  obtain ⟨t, final, he, hp, hc, hw, ho, hi, ht⟩ := countedLoop_execution_at blockGatherProgram
    1 0 2 9 10 19 m (12 * m + 3) (by omega) (by omega) rfl
    (RowInv initial m n source destination) hBody m 0 s (by omega) hpc hCounter h.count h.one h
  exact ⟨t, final, he, hp, hi, by omega⟩

def gatherReady (s : MachineState) : MachineState :=
  let ix := Function.update s.indices 2 1
  let ix := Function.update ix 4 2
  let ix := Function.update ix 1 0
  let ix := Function.update ix 8 (s.indices 0 * 2)
  let ix := Function.update ix 6 ((s.indices 20 - s.indices 0) * 2)
  let ix := Function.update ix 7 0
  let ix := Function.update ix 3 (s.indices 16)
  {s with pc := 9, indices := Function.update ix 5 (s.indices 17)}

theorem gather_setup (s : MachineState) (hpc : s.pc = 0) :
    execute blockGatherProgram 9 s = some (gatherReady s) := by
  simp [execute, step, blockGatherProgram, hpc, gatherReady]

theorem gatherReady_high (s : MachineState) (i : ℕ) (hi : 9 ≤ i) :
    (gatherReady s).indices i = s.indices i := by
  simp [gatherReady, Function.update_of_ne (by omega : i ≠ 2),
    Function.update_of_ne (by omega : i ≠ 4), Function.update_of_ne (by omega : i ≠ 1),
    Function.update_of_ne (by omega : i ≠ 8), Function.update_of_ne (by omega : i ≠ 6),
    Function.update_of_ne (by omega : i ≠ 7), Function.update_of_ne (by omega : i ≠ 3),
    Function.update_of_ne (by omega : i ≠ 5)]

/-- A complete uniform block read from ordinary row-major complex words.
Every setup, inner/outer guard, word read/write and address update is charged. -/
theorem blockGatherProgram_correct (m n source destination : ℕ) (initial : MachineState)
    (hNm : m ≤ n)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination)
    (hpc : initial.pc = 0) (hM : initial.indices 0 = m) (hN : initial.indices 20 = n)
    (hSource : initial.indices 16 = source) (hDestination : initial.indices 17 = destination) :
    ∃ t final, execute blockGatherProgram t initial = some final ∧ Halted blockGatherProgram final ∧
      final.pc = 19 ∧ t ≤ 12 * m * m + 5 * m + 10 ∧
      (∀ r < m, ∀ j < 2 * m,
        final.memory (destination + 2 * m * r + j) = initial.memory (source + 2 * n * r + j)) ∧
      (∀ a, a < destination ∨ destination + 2 * m * m ≤ a → final.memory a = initial.memory a) ∧
      (∀ a, source ≤ a → a < source + 2 * n * m → final.memory a = initial.memory a) ∧
      final.indices 0 = m ∧ final.indices 3 = source + 2 * n * m ∧
      final.indices 5 = destination + 2 * m * m ∧
      (∀ i, 9 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  have hInv0 : RowInv initial m n source destination 0 (gatherReady initial) := by
    constructor
    · simp [gatherReady, hSource]
    · simp [gatherReady, hDestination]
    · rfl
    · simp [gatherReady, hM]
    · simp [gatherReady, hM, Nat.mul_comm]
    · simp [gatherReady]
    · simp [gatherReady, hN, hM, Nat.mul_comm]
    · exact gatherReady_high initial
    · intro i hi; rfl
  obtain ⟨t, final, he, hp, hi, ht⟩ := rows_loop initial (gatherReady initial)
    m n source destination hNm hSeparate rfl (by simp [gatherReady]) hInv0
  refine ⟨9 + t, final, ?_, ?_, hp, by nlinarith, ?_, ?_, ?_, hi.count,
    hi.sourcePointer, hi.destinationPointer, hi.highIndices, hi.reals⟩
  · rw [execute_add, gather_setup initial hpc, Option.bind_some]
    exact he
  · change blockGatherProgram[final.pc]? = some .halt
    rw [hp]
    rfl
  · intro r hr j hj
    rw [hi.words]
    exact copiedRows_value initial.memory source destination (2 * n) (2 * m) m r j hr hj
  · intro a ha
    rw [hi.words]
    exact copiedRows_outside initial.memory source destination (2 * n) (2 * m) m a ha
  · intro a hLow hHigh
    rw [hi.words]
    apply copiedRows_outside
    rcases hSeparate with hLeft | hRight
    · right; omega
    · left; omega

def complexWord (memory : ℕ → ℝ) (base i : ℕ) : ℂ :=
  ⟨memory (base + 2 * i), memory (base + 2 * i + 1)⟩

theorem gathered_complex_entries (m n source destination : ℕ) (initial final : MachineState)
    (hWords : ∀ r < m, ∀ j < 2 * m,
      final.memory (destination + 2 * m * r + j) = initial.memory (source + 2 * n * r + j)) :
    ∀ r < m, ∀ c < m,
      complexWord final.memory destination (m * r + c) = complexWord initial.memory source (n * r + c) := by
  intro r hr c hc
  apply Complex.ext
  · simpa [complexWord, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hWords r hr (2 * c) (by omega)
  · simpa [complexWord, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc] using hWords r hr (2 * c + 1) (by omega)

theorem blockGather_clock_bound (m : ℕ) : 12 * m * m + 5 * m + 10 ≤ 27 * (m * m + 1) := by
  nlinarith [Nat.mul_self_le_mul_self (show m ≤ m + 1 by omega)]

theorem blockGatherProgram_in_caller (before after : Program) (stop : Instruction)
    (m n source destination : ℕ) (initial : MachineState) (hNm : m ≤ n)
    (hSeparate : destination + 2 * m * m ≤ source ∨ source + 2 * n * m ≤ destination)
    (hpc : initial.pc = before.length) (hM : initial.indices 0 = m) (hN : initial.indices 20 = n)
    (hSource : initial.indices 16 = source) (hDestination : initial.indices 17 = destination) :
    ∃ t final, execute (embedProgram before blockGatherProgram after stop) t initial = some final ∧
      (embedProgram before blockGatherProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length + 19 ∧ t ≤ 12 * m * m + 5 * m + 10 ∧
      (∀ r < m, ∀ c < m,
        complexWord final.memory destination (m * r + c) = complexWord initial.memory source (n * r + c)) ∧
      (∀ a, a < destination ∨ destination + 2 * m * m ≤ a → final.memory a = initial.memory a) ∧
      (∀ a, source ≤ a → a < source + 2 * n * m → final.memory a = initial.memory a) ∧
      final.indices 0 = m ∧ final.indices 3 = source + 2 * n * m ∧
      final.indices 5 = destination + 2 * m * m ∧
      (∀ i, 9 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  let start : MachineState := {initial with pc := 0}
  obtain ⟨t, result, he, hh, hp, ht, hw, hm, hms, h0, h3, h5, hi, hr⟩ :=
    blockGatherProgram_correct m n source destination start hNm hSeparate rfl hM hN hSource hDestination
  have hStart : relocateState before.length start = initial := by
    cases initial
    simp_all only [start, relocateState, Nat.add_zero]
  refine ⟨t, relocateState before.length result, ?_, ?_, ?_, ht,
    gathered_complex_entries m n source destination start result hw, hm, hms, h0, h3, h5, hi, hr⟩
  · have h := embedProgram_execute before blockGatherProgram after stop t start result he
    rw [hStart] at h
    exact h
  · exact embedProgram_halt_target before blockGatherProgram after stop result hh
  · change before.length + result.pc = _
    rw [hp]

end NLAMatrixBlockGather
