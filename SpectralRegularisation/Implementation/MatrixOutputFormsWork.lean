module

public import SpectralRegularisation.Implementation.MatrixLinearFormsWork

@[expose] public section

noncomputable section
namespace NLAMatrixOutputForms

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformMatrixSchedulerTerms NLAMatrixMemoryRefinement NLAMatrixLinearForms
open scoped BigOperators

/-! Actual q² output accumulation for the fixed controller. -/

/-- A word in a short segment of one matrix row belongs to that global row. -/
theorem word_segment_row_unique (base n row col target start width bit : ℕ)
    (hCol : col < n) (hEnd : start + width ≤ n) (hBit : bit < 2)
    (hLower : base + 2 * (target * n + start) ≤ base + 2 * (row * n + col) + bit)
    (hUpper : base + 2 * (row * n + col) + bit < base + 2 * (target * n + start) + 2 * width) :
    row = target := by
  apply Nat.le_antisymm
  · by_contra h
    have hNext : target + 1 ≤ row := by omega
    have hMul := Nat.mul_le_mul_right n hNext
    nlinarith only [hMul, hUpper, hEnd, Nat.zero_le col, Nat.zero_le bit]
  · by_contra h
    have hNext : row + 1 ≤ target := by omega
    have hMul := Nat.mul_le_mul_right n hNext
    nlinarith only [hMul, hLower, hCol, hBit, Nat.zero_le start]

theorem block_interval_unique (m i j u v : ℕ) (hu : u < m) (hv : v < m)
    (h : i * m + u = j * m + v) : i = j := by
  apply Nat.le_antisymm
  · by_contra hNot
    have hNext : j + 1 ≤ i := by omega
    have hMul := Nat.mul_le_mul_right m hNext
    nlinarith only [hMul, h, hv, Nat.zero_le u]
  · by_contra hNot
    have hNext : i + 1 ≤ j := by omega
    have hMul := Nat.mul_le_mul_right m hNext
    nlinarith only [hMul, h, hu, Nat.zero_le v]

/-- Distinct radix blocks have disjoint actual even and odd word locations. -/
theorem output_block_word_outside {q n m : ℕ} (base : ℕ) (hOrder : n = q * m)
    (row column targetRow targetColumn : Fin q) (u v : Fin m)
    (bit : ℕ) (hBit : bit < 2) (hDifferent : row ≠ targetRow ∨ column ≠ targetColumn) :
    ∀ t < m,
      base + 2 * (row.val * m * n + column.val * m) + 2 * (n * u.val + v.val) + bit <
        base + 2 * (targetRow.val * m * n + targetColumn.val * m) + 2 * n * t ∨
      base + 2 * (targetRow.val * m * n + targetColumn.val * m) + 2 * n * t + 2 * m ≤
        base + 2 * (row.val * m * n + column.val * m) + 2 * (n * u.val + v.val) + bit := by
  intro t ht
  by_contra hOutside
  push_neg at hOutside
  have hCol : column.val * m + v.val < n := by
    have hMul := Nat.mul_le_mul_right m column.isLt
    nlinarith only [hMul, hOrder, v.isLt]
  have hEnd : targetColumn.val * m + m ≤ n := by
    have hMul := Nat.mul_le_mul_right m targetColumn.isLt
    nlinarith only [hMul, hOrder]
  have hLower : base + 2 * ((targetRow.val * m + t) * n + targetColumn.val * m) ≤
      base + 2 * ((row.val * m + u.val) * n + (column.val * m + v.val)) + bit := by
    nlinarith only [hOutside.1]
  have hUpper : base + 2 * ((row.val * m + u.val) * n + (column.val * m + v.val)) + bit <
      base + 2 * ((targetRow.val * m + t) * n + targetColumn.val * m) + 2 * m := by
    nlinarith only [hOutside.2]
  have hRows := word_segment_row_unique base n (row.val * m + u.val)
    (column.val * m + v.val) (targetRow.val * m + t) (targetColumn.val * m) m bit
    hCol hEnd hBit hLower hUpper
  have hRowEq : row = targetRow := Fin.ext (block_interval_unique m row.val targetRow.val u.val t u.isLt ht hRows)
  have hColumns : targetColumn.val * m ≤ column.val * m + v.val ∧
      column.val * m + v.val < targetColumn.val * m + m := by
    rw [hRows] at hLower hUpper
    constructor <;> omega
  have hColumnEq : column = targetColumn := by
    apply Fin.ext
    apply Nat.le_antisymm
    · by_contra hNot
      have hNext : targetColumn.val + 1 ≤ column.val := by omega
      have hMul := Nat.mul_le_mul_right m hNext
      nlinarith only [hMul, hColumns.2, Nat.zero_le v.val]
    · by_contra hNot
      have hNext : column.val + 1 ≤ targetColumn.val := by omega
      have hMul := Nat.mul_le_mul_right m hNext
      nlinarith only [hMul, hColumns.1, v.isLt]
  exact hDifferent.elim (fun h => h hRowEq) (fun h => h hColumnEq)

theorem readBlock_other_output_frame {q n m : ℕ} (base : ℕ) (hOrder : n = q * m)
    (before after : ℕ → ℝ) (row column targetRow targetColumn : Fin q)
    (hDifferent : row ≠ targetRow ∨ column ≠ targetColumn)
    (hFrame : ∀ a, (∀ t < m,
      a < base + 2 * (targetRow.val * m * n + targetColumn.val * m) + 2 * n * t ∨
      base + 2 * (targetRow.val * m * n + targetColumn.val * m) + 2 * n * t + 2 * m ≤ a) →
      after a = before a) :
    readBlock after base n m row.val column.val = readBlock before base n m row.val column.val := by
  ext u v
  have hEven := hFrame _ (output_block_word_outside base hOrder row column targetRow targetColumn u v 0 (by decide) hDifferent)
  have hOdd := hFrame _ (output_block_word_outside base hOrder row column targetRow targetColumn u v 1 (by decide) hDifferent)
  simp only [Nat.add_zero] at hEven
  change Complex.mk (after _) (after _) = Complex.mk (before _) (before _)
  rw [hEven, hOdd]

theorem output_row_before_temp {q n m : ℕ} (base : ℕ) (hOrder : n = q * m)
    (row column : Fin q) (t : ℕ) (ht : t < m) :
    outputBlockAddress base n m row.val column.val + 2 * n * t + 2 * m ≤ tempBase base n := by
  have hRowMul := Nat.mul_le_mul_right m row.isLt
  have hColumnMul := Nat.mul_le_mul_right m column.isLt
  have hGlobalRow : row.val * m + t + 1 ≤ n := by
    nlinarith only [hRowMul, hOrder, ht]
  have hGlobalEnd : column.val * m + m ≤ n := by
    nlinarith only [hColumnMul, hOrder]
  have hRows := Nat.mul_le_mul_right n hGlobalRow
  unfold outputBlockAddress tempBase
  nlinarith only [hRows, hGlobalEnd]

theorem output_rectangle_frame (before after : ℕ → ℝ) {q n m : ℕ} (base : ℕ)
    (hOrder : n = q * m) (row column : Fin q)
    (hFrame : ∀ a, (∀ t < m, a < outputBlockAddress base n m row.val column.val + 2 * n * t ∨
      outputBlockAddress base n m row.val column.val + 2 * n * t + 2 * m ≤ a) → after a = before a) :
    ∀ a, a < base + 4 * n * n ∨ tempBase base n ≤ a → after a = before a := by
  intro a ha
  apply hFrame
  intro t ht
  rcases ha with hLow | hHigh
  · left
    unfold outputBlockAddress
    omega
  · exact Or.inr ((output_row_before_temp base hOrder row column t ht).trans hHigh)

/-- One coefficient update stated on every actual C block; distinct block
words are framed by the address proof, not assumed to retain their values. -/
theorem resume_c_term_blocks {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (row column : Fin q) (s : MachineState)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = childBase base n + 4 * m * m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients) :
    ∃ ticks final, ChainExecution (resumeTermSources q R row.val column.val) s ticks final ∧
      ticks ≤ 18 * m * m + 5 * m + 35 ∧ CoreMetadataFrame s final ∧
      (∀ i j : Fin q, readBlock final.memory (base + 4 * n * n) n m i.val j.val =
        readBlock s.memory (base + 4 * n * n) n m i.val j.val +
          (if i = row ∧ j = column then scheme.c rank row column else 0) •
            readMatrix s.memory (childBase base n + 4 * m * m) m) ∧
      readMatrix final.memory (childBase base n + 4 * m * m) m =
        readMatrix s.memory (childBase base n + 4 * m * m) m ∧
      (∀ a, a < base + 4 * n * n ∨ tempBase base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, final, hTrace, hTicks, hMeta, hUpdate, hSourceFrame, hMemory, hRegisters⟩ :=
    resume_c_term_trace scheme n m base coefficients rank row column s hNm hOrder
      hN hRank hM hSource hBase hZero hCoefficients hTable
  refine ⟨ticks, final, hTrace, hTicks, hMeta, ?_, hSourceFrame,
    output_rectangle_frame s.memory final.memory base hOrder row column hMemory, hRegisters⟩
  intro i j
  by_cases hSame : i = row ∧ j = column
  · rcases hSame with ⟨rfl, rfl⟩
    simp only [and_self, ite_true]
    ext u v
    exact hUpdate u v
  · simp only [hSame, ite_false, zero_smul, add_zero]
    apply readBlock_other_output_frame (base + 4 * n * n) hOrder s.memory final.memory i j row column
    · tauto
    · simpa only [outputBlockAddress] using hMemory


def outputFoldSources (q R : ℕ) (positions : List (Fin q × Fin q)) : List Program :=
  positions.flatMap (fun p => resumeTermSources q R p.1.val p.2.val)

def outputFoldWeight {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (rank : Fin R)
    (positions : List (Fin q × Fin q)) (row column : Fin q) : ℚ :=
  (positions.map (fun p => if row = p.1 ∧ column = p.2 then scheme.c rank p.1 p.2 else 0)).sum

theorem outputFoldWeight_cons {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (rank : Fin R)
    (p : Fin q × Fin q) (rest : List (Fin q × Fin q)) (row column : Fin q) :
    outputFoldWeight scheme rank (p :: rest) row column =
      (if row = p.1 ∧ column = p.2 then scheme.c rank p.1 p.2 else 0) +
        outputFoldWeight scheme rank rest row column := by
  simp [outputFoldWeight]

theorem outputFoldWeight_full {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (rank : Fin R) (row column : Fin q) :
    outputFoldWeight scheme rank (inputPositions q) row column = scheme.c rank row column := by
  simp only [outputFoldWeight, inputPositions, List.map_flatMap, List.map_map, Function.comp_def]
  rw [list_sum_flatMap_eq]
  simp_rw [← Fin.sum_univ_def]
  simp [ite_and]

theorem outputFoldSources_full (q R : ℕ) :
    outputFoldSources q R (inputPositions q) = fixedBlockSources q (resumeTermSources q R) := by
  simp only [outputFoldSources, inputPositions, List.flatMap_assoc, fixedBlockSources]
  apply congrArg (fun f : Fin q → List Program => (List.finRange q).flatMap f)
  funext row
  generalize hColumns : List.finRange q = columns
  clear hColumns
  induction columns with
  | nil => rfl
  | cons column rest ih => simp [ih]

/-- A finite output traversal executes its concrete sources and derives all
block values and memory frames; it has no supplied per-term execution oracle. -/
theorem outputFoldSources_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (positions : List (Fin q × Fin q))
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (s : MachineState) (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = childBase base n + 4 * m * m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients) :
    ∃ ticks final, ChainExecution (outputFoldSources q R positions) s ticks final ∧
      ticks ≤ positions.length * (18 * m * m + 5 * m + 35) ∧ CoreMetadataFrame s final ∧
      (∀ i j : Fin q, readBlock final.memory (base + 4 * n * n) n m i.val j.val =
        readBlock s.memory (base + 4 * n * n) n m i.val j.val +
          outputFoldWeight scheme rank positions i j • readMatrix s.memory (childBase base n + 4 * m * m) m) ∧
      readMatrix final.memory (childBase base n + 4 * m * m) m =
        readMatrix s.memory (childBase base n + 4 * m * m) m ∧
      (∀ a, a < base + 4 * n * n ∨ tempBase base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  induction positions generalizing s with
  | nil =>
    refine ⟨0, s, ChainExecution.nil s, by simp, coreMetadata_refl s, ?_, rfl, ?_, ?_⟩
    · intro i j
      simp [outputFoldWeight]
    · intro a ha; rfl
    · intro i hi; rfl
  | cons p rest ih =>
    obtain ⟨oneTicks, middle, hOne, hOneTicks, hOneMeta, hOneBlocks, hOneSource, hOneMemory, hOneRegisters⟩ :=
      resume_c_term_blocks scheme n m base coefficients rank p.1 p.2 s hNm hOrder
        hN hRank hM hSource hBase hZero hCoefficients hTable
    have hMiddleLow : ∀ a, a < tempBase base 0 → middle.memory a = s.memory a := by
      intro a ha
      apply hOneMemory a
      left
      simp only [tempBase, Nat.mul_zero, Nat.add_zero] at ha
      omega
    have hMiddleTable : CoefficientTable scheme middle.memory coefficients :=
      coefficient_table_preserved_low scheme base coefficients 0 middle.memory s.memory
        hMiddleLow hTableBefore hTable
    obtain ⟨tailTicks, final, hTail, hTailTicks, hTailMeta, hTailBlocks, hTailSource, hTailMemory, hTailRegisters⟩ :=
      ih middle ((hOneMeta 64 (by decide)).trans hN) ((hOneMeta 65 (by decide)).trans hRank)
        ((hOneMeta 66 (by decide)).trans hM) ((hOneMeta 70 (by decide)).trans hSource)
        ((hOneMeta 1001 (by decide)).trans hBase) ((hOneMeta 1011 (by decide)).trans hZero)
        ((hOneMeta 1023 (by decide)).trans hCoefficients) hMiddleTable
    refine ⟨oneTicks + tailTicks, final, ?_, ?_, coreMetadata_trans hOneMeta hTailMeta,
      ?_, hTailSource.trans hOneSource, ?_, ?_⟩
    · simpa [outputFoldSources] using chainExecution_append hOne hTail
    · simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    · intro i j
      rw [hTailBlocks i j, hOneBlocks i j, hOneSource, outputFoldWeight_cons]
      rw [add_smul, add_assoc]
    · intro a ha
      exact (hTailMemory a ha).trans (hOneMemory a ha)
    · intro i hi
      exact (hTailRegisters i hi).trans (hOneRegisters i hi)

/-- The q² traversal applies the c-coefficient to each actual output block
while retaining the one computed child product for all of those updates. -/
theorem output_full_fold_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (s : MachineState) (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = childBase base n + 4 * m * m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients) :
    ∃ ticks final, ChainExecution (fixedBlockSources q (resumeTermSources q R)) s ticks final ∧
      ticks ≤ 23 * n * n + 40 * q * q ∧ CoreMetadataFrame s final ∧
      (∀ i j : Fin q, readBlock final.memory (base + 4 * n * n) n m i.val j.val =
        readBlock s.memory (base + 4 * n * n) n m i.val j.val +
          scheme.c rank i j • readMatrix s.memory (childBase base n + 4 * m * m) m) ∧
      readMatrix final.memory (childBase base n + 4 * m * m) m =
        readMatrix s.memory (childBase base n + 4 * m * m) m ∧
      (∀ a, a < base + 4 * n * n ∨ tempBase base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, final, hTrace, hTicks, hMeta, hBlocks, hChild, hMemory, hRegisters⟩ :=
    outputFoldSources_trace scheme n m base coefficients rank (inputPositions q) hNm hOrder hTableBefore
      s hN hRank hM hSource hBase hZero hCoefficients hTable
  rw [outputFoldSources_full] at hTrace
  rw [inputPositions_length] at hTicks
  have hSmall : m ≤ m * m + 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · decide
    · have hMul := Nat.mul_le_mul_left m hm
      nlinarith only [hMul]
  have hClock : q*q*(18*m*m+5*m+35) ≤ 23*n*n+40*q*q := by
    rw [hOrder]
    nlinarith only [Nat.mul_le_mul_left (q*q*5) hSmall]
  refine ⟨ticks, final, hTrace, hTicks.trans hClock, hMeta, ?_, hChild, hMemory, hRegisters⟩
  intro i j
  simpa only [outputFoldWeight_full] using hBlocks i j


def rankAdvanced (s : MachineState) : MachineState :=
  {s with pc := 1, indices := Function.update s.indices 65 (s.indices 65 + 1)}

theorem rank_advance_execute (s : MachineState) (hOne : s.indices 1009 = 1) :
    execute [.indexAdd 65 65 1009 1, .halt] 1 {s with pc := 0} = some (rankAdvanced s) := by
  simp [execute, step, rankAdvanced, hOne]

theorem resumeSources_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (s : MachineState) (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = childBase base n + 4 * m * m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hOne : s.indices 1009 = 1) (hTable : CoefficientTable scheme s.memory coefficients) :
    ∃ ticks final, ChainExecution (resumeSources q R) s ticks final ∧
      ticks ≤ 23 * n * n + 40 * q * q + 2 ∧
      final.indices 64 = n ∧ final.indices 65 = rank.val + 1 ∧ final.indices 66 = m ∧
      (∀ i, 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i j : Fin q, readBlock final.memory (base + 4 * n * n) n m i.val j.val =
        readBlock s.memory (base + 4 * n * n) n m i.val j.val +
          scheme.c rank i j • readMatrix s.memory (childBase base n + 4 * m * m) m) ∧
      readMatrix final.memory (childBase base n + 4 * m * m) m =
        readMatrix s.memory (childBase base n + 4 * m * m) m ∧
      (∀ a, a < base + 4 * n * n ∨ tempBase base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨foldTicks, folded, hFold, hFoldTicks, hFoldMeta, hBlocks, hChild, hMemory, hRegisters⟩ :=
    output_full_fold_trace scheme n m base coefficients rank hNm hOrder hTableBefore
      s hN hRank hM hSource hBase hZero hCoefficients hTable
  have hAdvance := rank_advance_execute folded ((hFoldMeta 1009 (by decide)).trans hOne)
  have hHalt : Halted [.indexAdd 65 65 1009 1, .halt] (rankAdvanced folded) := by
    simp [Halted, rankAdvanced]
  have hTrace := ChainExecution.cons [.indexAdd 65 65 1009 1, .halt] [] folded
    (rankAdvanced folded) (rankAdvanced folded) 1 0 hAdvance hHalt (ChainExecution.nil _)
  have hFull := chainExecution_append hFold hTrace
  refine ⟨foldTicks + 2, rankAdvanced folded, ?_, by omega, ?_, ?_, ?_, ?_,
    hBlocks, hChild, hMemory, hRegisters⟩
  · simpa [resumeSources] using hFull
  · simpa [rankAdvanced] using (hFoldMeta 64 (by decide)).trans hN
  · simp [rankAdvanced, (hFoldMeta 65 (by decide)).trans hRank]
  · simpa [rankAdvanced] using (hFoldMeta 66 (by decide)).trans hM
  · intro i hi
    simpa [rankAdvanced, Function.update_of_ne (by omega : i ≠ 65)] using hFoldMeta i (by omega)

/-- Complete actual return-side accumulation and rank advancement, positioned
inside the single uniform controller and ending at its shared rank guard. -/
theorem core_resume_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (s : MachineState) (hpc : s.pc = coreLabel q R 7)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = childBase base n + 4 * m * m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hOne : s.indices 1009 = 1) (hTable : CoefficientTable scheme s.memory coefficients) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧
      final.pc = coreLabel q R 3 ∧ ticks ≤ 23 * n * n + 40 * q * q + 2 ∧
      final.indices 64 = n ∧ final.indices 65 = rank.val + 1 ∧ final.indices 66 = m ∧
      (∀ i, 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i j : Fin q, readBlock final.memory (base + 4 * n * n) n m i.val j.val =
        readBlock s.memory (base + 4 * n * n) n m i.val j.val +
          scheme.c rank i j • readMatrix s.memory (childBase base n + 4 * m * m) m) ∧
      readMatrix final.memory (childBase base n + 4 * m * m) m =
        readMatrix s.memory (childBase base n + 4 * m * m) m ∧
      (∀ a, a < base + 4 * n * n ∨ tempBase base n ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, result, hTrace, ht, hNFinal, hRankFinal, hMFinal, hIndices, hBlocks, hChild, hMemory, hRegisters⟩ :=
    resumeSources_trace scheme n m base coefficients rank hNm hOrder hTableBefore
      s hN hRank hM hSource hBase hZero hCoefficients hOne hTable
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 7
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[7]'(by simp [coreParts_length]) =
      chainFragment (resumeSources q R) 3 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ chainCode (resumeSources q R) (coreLabel q R 7) (coreLabel q R 3) ++ after at hProgram
  change before.length = coreLabel q R 7 at hLength
  rw [← hLength] at hProgram
  have he := chainExecution_compile hTrace before after (coreLabel q R 3)
  have hNonempty : resumeSources q R ≠ [] := by
    simp only [resumeSources, ne_eq, List.append_eq_nil_iff, List.cons_ne_self, and_false, not_false_eq_true]
  simp only [if_neg hNonempty] at he
  rw [← hProgram] at he
  have hStart : {s with pc := before.length} = s := by rw [hLength, ← hpc]
  rw [hStart] at he
  exact ⟨ticks, {result with pc := coreLabel q R 3}, he, rfl, ht, hNFinal, hRankFinal, hMFinal,
    hIndices, hBlocks, hChild, hMemory, hRegisters⟩

end NLAMatrixOutputForms

