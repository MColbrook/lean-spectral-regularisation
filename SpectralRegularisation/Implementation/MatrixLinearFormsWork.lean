module

public import SpectralRegularisation.Implementation.UniformMatrixSchedulerTermsWork
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

noncomputable section

namespace NLAMatrixLinearForms

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformMatrixSchedulerTerms NLAMatrixMemoryRefinement
open scoped BigOperators

/-! Actual materialized linear-form terms for the uniform matrix controller.
Full finite-block/rank/level assembly and the root wrapper are still open. -/

def parentInputBase (base n side : ℕ) : ℕ := base + 2 * side * n * n

def inputBlockAddress (base n m side row column : ℕ) : ℕ :=
  parentInputBase base n side + 2 * (row * m * n + column * m)

def childInputBase (child m side : ℕ) : ℕ := child + 2 * side * m * m

def coefficientOffset (q R side row column : ℕ) : ℕ := side * (R * q * q) + row * q + column

def coefficientWordAddress (q R side row column rank base : ℕ) : ℕ :=
  base + (rank * q * q + coefficientOffset q R side row column)

theorem dense_rectangle_outside (m base a : ℕ) (h : a < base ∨ base + 2 * m * m ≤ a) :
    ∀ r < m, a < base + 2 * m * r ∨ base + 2 * m * r + 2 * m ≤ a := by
  intro r hr
  rcases h with h | h
  · exact Or.inl (by omega)
  · right
    have hRow := Nat.mul_le_mul_left (2 * m) hr
    nlinarith

/-- One actual term of a materialized child input. The rational operand is
identified by one ordinary table word; no block/linear-form value or execution
trace is supplied. The full scheme writer will discharge this word contract. -/
theorem childTermSources_trace (q R side row column n m base child rank coefficients : ℕ)
    (α : ℚ) (s : MachineState) (hNm : m ≤ n)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank) (hM : s.indices 66 = m)
    (hChild : s.indices 70 = child) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hWord : s.memory (coefficientWordAddress q R side row column rank coefficients) = (α : ℝ))
    (hSourceBefore : inputBlockAddress base n m side row column + 2 * n * m ≤ tempBase base n)
    (hChildAfter : tempBase base n + 2 * m * m ≤ childInputBase child m side)
    (hWordBefore : coefficientWordAddress q R side row column rank coefficients < tempBase base n) :
    ∃ ticks final, ChainExecution (childTermSources q R side row column) s ticks final ∧
      ticks ≤ 59 * (m * m + 1) + 67 ∧ CoreMetadataFrame s final ∧
      (∀ r c : Fin m, readMatrix final.memory (childInputBase child m side) m r c =
        readMatrix s.memory (childInputBase child m side) m r c +
          α • readBlock s.memory (parentInputBase base n side) n m row column r c) ∧
      (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
        (a < childInputBase child m side ∨ childInputBase child m side + 2 * m * m ≤ a) →
          final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let sourceReady := blockAddressOutcome {s with pc := 0} 16 1001 64 (2 * side) row column
  have hSource := blockAddress_execute 16 1001 64 (2 * side) row column {s with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 16 1001 64 (2 * side) row column) 12 {s with pc := 0} = some sourceReady at hSource
  have hSourceHalt : Halted (blockAddressProgram 16 1001 64 (2 * side) row column) sourceReady := by
    simp [Halted, sourceReady, blockAddressOutcome, blockAddressProgram]
  have hSourceMeta : CoreMetadataFrame s sourceReady :=
    blockAddress_coreMetadata {s with pc := 0} 16 1001 64 (2 * side) row column (Or.inl rfl)
  have hSourcePointer : sourceReady.indices 16 = inputBlockAddress base n m side row column := by
    simp [sourceReady, blockAddressOutcome, inputBlockAddress, parentInputBase, hN, hM, hBase]
    ring
  have hSourceN : sourceReady.indices 64 = n := (hSourceMeta _ (by decide)).trans hN
  have hSourceBase : sourceReady.indices 1001 = base := (hSourceMeta _ (by decide)).trans hBase
  let tempReady := blockAddressOutcome {sourceReady with pc := 0} 17 1001 64 6 0 0
  have hTemp := blockAddress_execute 17 1001 64 6 0 0 {sourceReady with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 17 1001 64 6 0 0) 12 {sourceReady with pc := 0} = some tempReady at hTemp
  have hTempHalt : Halted (blockAddressProgram 17 1001 64 6 0 0) tempReady := by
    simp [Halted, tempReady, blockAddressOutcome, blockAddressProgram]
  have hTempMeta : CoreMetadataFrame s tempReady := coreMetadata_trans hSourceMeta
    (blockAddress_coreMetadata {sourceReady with pc := 0} 17 1001 64 6 0 0 (Or.inr rfl))
  have hTempPointer : tempReady.indices 17 = tempBase base n := by
    simp [tempReady, blockAddressOutcome, tempBase, hSourceN, hSourceBase]
    ring
  have hTempSource : tempReady.indices 16 = inputBlockAddress base n m side row column := by
    simpa [tempReady, blockAddressOutcome] using hSourcePointer
  have hTempZero : tempReady.indices 1011 = 0 := (hTempMeta _ (by decide)).trans hZero
  let gatherReady := gatherArgumentsReady {tempReady with pc := 0}
  have hArguments := gatherSetup_execute {tempReady with pc := 0} rfl hTempZero
  change execute gatherSetup 2 {tempReady with pc := 0} = some gatherReady at hArguments
  have hArgumentsHalt : Halted gatherSetup gatherReady := by simp [Halted, gatherReady, gatherArgumentsReady, gatherSetup]
  have hArgumentsMeta : CoreMetadataFrame s gatherReady := coreMetadata_trans hTempMeta
    (gatherArguments_coreMetadata {tempReady with pc := 0})
  have hGatherM : gatherReady.indices 0 = m := by
    simpa [gatherReady, gatherArgumentsReady] using (hTempMeta 66 (by decide)).trans hM
  have hGatherN : gatherReady.indices 20 = n := by
    simpa [gatherReady, gatherArgumentsReady] using (hTempMeta 64 (by decide)).trans hN
  have hGatherSource : gatherReady.indices 16 = inputBlockAddress base n m side row column := by
    simpa [gatherReady, gatherArgumentsReady] using hTempSource
  have hGatherDestination : gatherReady.indices 17 = tempBase base n := by
    simpa [gatherReady, gatherArgumentsReady] using hTempPointer
  obtain ⟨gatherTicks, gathered, hGather, hGatherHalt, hGatherTicks, hGatherMatrix,
      hGatherMemory, hGatherIndices, hGatherRegisters⟩ := gather_block_correct m n
    (parentInputBase base n side) row column (tempBase base n) {gatherReady with pc := 0}
    hNm (Or.inr hSourceBefore) rfl hGatherM hGatherN hGatherSource hGatherDestination
  have hGatherMeta : CoreMetadataFrame s gathered := coreMetadata_trans hArgumentsMeta
    (coreMetadata_of_high hGatherIndices)
  have hOldChild : readMatrix gathered.memory (childInputBase child m side) m =
      readMatrix s.memory (childInputBase child m side) m :=
    readMatrix_after_frame gathered.memory s.memory (childInputBase child m side) m
      (tempBase base n) (2 * m * m) hGatherMemory hChildAfter
  have hGatherWord : gathered.memory (coefficientWordAddress q R side row column rank coefficients) = (α : ℝ) :=
    (hGatherMemory _ (Or.inl hWordBefore)).trans hWord
  let loaded := coefficientLoadOutcome {gathered with pc := 0} q (coefficientOffset q R side row column)
  have hLoad := coefficientLoad_execute q (coefficientOffset q R side row column) {gathered with pc := 0} rfl
  change execute (coefficientLoadProgram q (coefficientOffset q R side row column)) 6 {gathered with pc := 0} = some loaded at hLoad
  have hLoadHalt : Halted (coefficientLoadProgram q (coefficientOffset q R side row column)) loaded := by
    simp [Halted, loaded, coefficientLoadOutcome, coefficientLoadProgram]
  have hLoadMeta : CoreMetadataFrame s loaded := coreMetadata_trans hGatherMeta
    (coefficientLoad_coreMetadata {gathered with pc := 0} q (coefficientOffset q R side row column))
  have hLoadedValue : loaded.registers 8 = (α : ℝ) := by
    change gathered.memory (gathered.indices 1023 +
      (gathered.indices 65 * (q * q) + coefficientOffset q R side row column)) = _
    rw [(hGatherMeta 1023 (by decide)).trans hCoefficients, (hGatherMeta 65 (by decide)).trans hRank]
    have hAddress : coefficients + (rank * (q * q) + coefficientOffset q R side row column) =
        coefficientWordAddress q R side row column rank coefficients := by
      unfold coefficientWordAddress
      ring
    rw [hAddress]
    exact hGatherWord
  let denseSource := blockAddressOutcome {loaded with pc := 0} 16 1001 64 6 0 0
  have hDenseSource := blockAddress_execute 16 1001 64 6 0 0 {loaded with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 16 1001 64 6 0 0) 12 {loaded with pc := 0} = some denseSource at hDenseSource
  have hDenseSourceHalt : Halted (blockAddressProgram 16 1001 64 6 0 0) denseSource := by
    simp [Halted, denseSource, blockAddressOutcome, blockAddressProgram]
  have hDenseSourceMeta : CoreMetadataFrame s denseSource := coreMetadata_trans hLoadMeta
    (blockAddress_coreMetadata {loaded with pc := 0} 16 1001 64 6 0 0 (Or.inl rfl))
  have hDensePointer : denseSource.indices 16 = tempBase base n := by
    simp [denseSource, blockAddressOutcome, tempBase,
      (hLoadMeta 1001 (by decide)).trans hBase, (hLoadMeta 64 (by decide)).trans hN]
    ring
  let denseDestination := blockAddressOutcome {denseSource with pc := 0} 17 70 66 (2 * side) 0 0
  have hDenseDestination := blockAddress_execute 17 70 66 (2 * side) 0 0 {denseSource with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 17 70 66 (2 * side) 0 0) 12 {denseSource with pc := 0} = some denseDestination at hDenseDestination
  have hDenseDestinationHalt : Halted (blockAddressProgram 17 70 66 (2 * side) 0 0) denseDestination := by
    simp [Halted, denseDestination, blockAddressOutcome, blockAddressProgram]
  have hDenseDestinationMeta : CoreMetadataFrame s denseDestination := coreMetadata_trans hDenseSourceMeta
    (blockAddress_coreMetadata {denseSource with pc := 0} 17 70 66 (2 * side) 0 0 (Or.inr rfl))
  have hDestinationPointer : denseDestination.indices 17 = childInputBase child m side := by
    simp [denseDestination, blockAddressOutcome, childInputBase,
      (hDenseSourceMeta 70 (by decide)).trans hChild, (hDenseSourceMeta 66 (by decide)).trans hM]
    ring
  have hDestinationSource : denseDestination.indices 16 = tempBase base n := by
    simpa [denseDestination, blockAddressOutcome] using hDensePointer
  have hDestinationZero : denseDestination.indices 1011 = 0 := (hDenseDestinationMeta _ (by decide)).trans hZero
  let axpyReady := childAxpyArgumentsReady {denseDestination with pc := 0}
  have hAxpyArguments := childAxpySetup_execute {denseDestination with pc := 0} rfl hDestinationZero
  change execute childAxpySetup 2 {denseDestination with pc := 0} = some axpyReady at hAxpyArguments
  have hAxpyArgumentsHalt : Halted childAxpySetup axpyReady := by
    simp [Halted, axpyReady, childAxpyArgumentsReady, childAxpySetup]
  have hAxpyMeta : CoreMetadataFrame s axpyReady := coreMetadata_trans hDenseDestinationMeta
    (childAxpyArguments_coreMetadata {denseDestination with pc := 0})
  have hAxpyM : axpyReady.indices 0 = m := by
    simpa [axpyReady, childAxpyArgumentsReady] using (hDenseDestinationMeta 66 (by decide)).trans hM
  have hAxpyN : axpyReady.indices 20 = m := by
    simpa [axpyReady, childAxpyArgumentsReady] using (hDenseDestinationMeta 66 (by decide)).trans hM
  have hAxpySource : axpyReady.indices 16 = tempBase base n := by
    simpa [axpyReady, childAxpyArgumentsReady] using hDestinationSource
  have hAxpyDestination : axpyReady.indices 17 = childInputBase child m side := by
    simpa [axpyReady, childAxpyArgumentsReady] using hDestinationPointer
  have hAxpyValue : axpyReady.registers 8 = (α : ℝ) := hLoadedValue
  have hAxpyMemoryEq : axpyReady.memory = gathered.memory := rfl
  obtain ⟨axpyTicks, output, hAxpy, hAxpyHalt, hAxpyTicks, hAxpyMatrix,
      hAxpyMemory, hAxpyIndices, hAxpyRegisters⟩ := accumulate_block_correct m m
    (tempBase base n) (childInputBase child m side) 0 0 {axpyReady with pc := 0}
    le_rfl (Or.inl (by simpa using hChildAfter)) rfl hAxpyM hAxpyN hAxpySource (by simpa using hAxpyDestination)
  have tail9 := ChainExecution.cons _ [] axpyReady output output axpyTicks 0 hAxpy hAxpyHalt (ChainExecution.nil output)
  have tail8 := ChainExecution.cons _ _ denseDestination _ _ _ _ hAxpyArguments hAxpyArgumentsHalt tail9
  have tail7 := ChainExecution.cons _ _ denseSource _ _ _ _ hDenseDestination hDenseDestinationHalt tail8
  have tail6 := ChainExecution.cons _ _ loaded _ _ _ _ hDenseSource hDenseSourceHalt tail7
  have tail5 := ChainExecution.cons _ _ gathered _ _ _ _ hLoad hLoadHalt tail6
  have tail4 := ChainExecution.cons _ _ gatherReady _ _ _ _ hGather hGatherHalt tail5
  have tail3 := ChainExecution.cons _ _ tempReady _ _ _ _ hArguments hArgumentsHalt tail4
  have tail2 := ChainExecution.cons _ _ sourceReady _ _ _ _ hTemp hTempHalt tail3
  have fullTrace := ChainExecution.cons _ _ s _ _ _ _ hSource hSourceHalt tail2
  have hTrace : ChainExecution (childTermSources q R side row column) s (gatherTicks + axpyTicks + 67) output := by
    convert fullTrace using 1 <;> simp [childTermSources, coefficientOffset] <;> omega
  refine ⟨_, output, hTrace, by omega, coreMetadata_trans hAxpyMeta (coreMetadata_of_high hAxpyIndices), ?_, ?_, ?_⟩
  · intro r c
    have hUpdate : readMatrix output.memory (childInputBase child m side) m r c =
        readMatrix gathered.memory (childInputBase child m side) m r c +
          ((α : ℝ) : ℂ) * readMatrix gathered.memory (tempBase base n) m r c := by
      simpa only [readBlock, readMatrix, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, hAxpyValue, hAxpyMemoryEq] using hAxpyMatrix r c
    rw [hOldChild, hGatherMatrix, rational_complex_action] at hUpdate
    exact hUpdate
  · intro a hOutsideTemp hOutsideChild
    have hOutput : output.memory a = gathered.memory a := by
      simpa only [hAxpyMemoryEq] using hAxpyMemory a
        (by simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using
          dense_rectangle_outside m (childInputBase child m side) a hOutsideChild)
    exact hOutput.trans (hGatherMemory a hOutsideTemp)
  · intro i hi
    rw [hAxpyRegisters i (by omega)]
    change (Function.update gathered.registers 8 _) i = s.registers i
    rw [Function.update_of_ne (by omega : i ≠ 8)]
    exact hGatherRegisters i (by omega)

/-- Layout arithmetic discharges the coarse gather separation even for the
last block of B. It needs no rounded address or stored-size certificate. -/
theorem parent_block_before_temp (q n m base side row column : ℕ)
    (hOrder : n = q * m) (hSide : side ≤ 1) (hRow : row < q) (hColumn : column < q) :
    inputBlockAddress base n m side row column + 2 * n * m ≤ tempBase base n := by
  have hRowEnd : row * m + m ≤ n := by
    have h := Nat.mul_le_mul_right m hRow
    nlinarith
  have hColumnEnd : column * m ≤ n := by
    have h := Nat.mul_le_mul_right m hColumn
    nlinarith
  have hRowScale := Nat.mul_le_mul_right n hRowEnd
  have hSideScale := Nat.mul_le_mul_right (n * n) hSide
  have hSquare : n ≤ n * n := by
    cases n with
    | zero => simp
    | succ k => nlinarith
  unfold inputBlockAddress parentInputBase tempBase
  nlinarith

theorem child_input_after_temp (n m base side : ℕ) (hM : m ≤ n) :
    tempBase base n + 2 * m * m ≤ childInputBase (childBase base n) m side := by
  have hSquare := Nat.mul_self_le_mul_self hM
  have hSide : 0 ≤ 2 * side * m * m := Nat.zero_le _
  unfold tempBase childInputBase childBase
  nlinarith

theorem coefficient_word_before_arena (q R base coefficients n side : ℕ)
    (rank : Fin R) (row column : Fin q) (hSide : side ≤ 2)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    coefficientWordAddress q R side row.val column.val rank.val coefficients < tempBase base n := by
  have hRow := coefficientRow_lt R q rank row column
  have hSideScale := Nat.mul_le_mul_right (R * q * q) hSide
  unfold coefficientWordAddress coefficientOffset tempBase
  omega
theorem coefficient_table_word_a {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (memory : ℕ → ℝ) (base : ℕ) (rank : Fin R) (row column : Fin q)
    (hTable : CoefficientTable scheme memory base) :
    memory (coefficientWordAddress q R 0 row.val column.val rank.val base) = (scheme.a rank row column : ℝ) := by
  have hAddress : coefficientWordAddress q R 0 row.val column.val rank.val base =
      base + (rank.val * q * q + row.val * q + column.val) := by
    unfold coefficientWordAddress coefficientOffset
    ring
  rw [hAddress]
  exact (hTable rank row column).1

theorem coefficient_table_word_b {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (memory : ℕ → ℝ) (base : ℕ) (rank : Fin R) (row column : Fin q)
    (hTable : CoefficientTable scheme memory base) :
    memory (coefficientWordAddress q R 1 row.val column.val rank.val base) = (scheme.b rank row column : ℝ) := by
  have hAddress : coefficientWordAddress q R 1 row.val column.val rank.val base =
      base + (R * q * q + (rank.val * q * q + row.val * q + column.val)) := by
    unfold coefficientWordAddress coefficientOffset
    ring
  rw [hAddress]
  exact (hTable rank row column).2.1

theorem coefficient_table_word_c {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (memory : ℕ → ℝ) (base : ℕ) (rank : Fin R) (row column : Fin q)
    (hTable : CoefficientTable scheme memory base) :
    memory (coefficientWordAddress q R 2 row.val column.val rank.val base) = (scheme.c rank row column : ℝ) := by
  have hAddress : coefficientWordAddress q R 2 row.val column.val rank.val base =
      base + (2 * (R * q * q) + (rank.val * q * q + row.val * q + column.val)) := by
    unfold coefficientWordAddress coefficientOffset
    ring
  rw [hAddress]
  exact (hTable rank row column).2.2

/-- Actual A-term execution with the precise finite-scheme coefficients. All
word and buffer contracts are derived from the initialized table/radix layout. -/
theorem child_a_term_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (row column : Fin q) (s : MachineState)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hChild : s.indices 70 = childBase base n) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    ∃ ticks final, ChainExecution (childTermSources q R 0 row.val column.val) s ticks final ∧
      ticks ≤ 59 * (m * m + 1) + 67 ∧ CoreMetadataFrame s final ∧
      (∀ r c : Fin m, readMatrix final.memory (childBase base n) m r c =
        readMatrix s.memory (childBase base n) m r c +
          scheme.a rank row column • readBlock s.memory base n m row.val column.val r c) ∧
      (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
        (a < childBase base n ∨ childBase base n + 2 * m * m ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, final, hTrace, ht, hMeta, hUpdate, hMemory, hRegisters⟩ :=
    childTermSources_trace q R 0 row.val column.val n m base (childBase base n) rank.val coefficients
      (scheme.a rank row column) s hNm hN hRank hM hChild hBase hZero hCoefficients
      (coefficient_table_word_a scheme s.memory coefficients rank row column hTable)
      (parent_block_before_temp q n m base 0 row.val column.val hOrder (by decide) row.isLt column.isLt)
      (child_input_after_temp n m base 0 hNm)
      (coefficient_word_before_arena q R base coefficients n 0 rank row column (by decide) hTableBefore)
  refine ⟨ticks, final, hTrace, ht, hMeta, ?_, ?_, hRegisters⟩
  · simpa [childInputBase, parentInputBase] using hUpdate
  · simpa [childInputBase] using hMemory

/-- Actual B-term execution, using the separately stored b-coefficient block. -/
theorem child_b_term_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (row column : Fin q) (s : MachineState)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hChild : s.indices 70 = childBase base n) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    ∃ ticks final, ChainExecution (childTermSources q R 1 row.val column.val) s ticks final ∧
      ticks ≤ 59 * (m * m + 1) + 67 ∧ CoreMetadataFrame s final ∧
      (∀ r c : Fin m, readMatrix final.memory (childBase base n + 2 * m * m) m r c =
        readMatrix s.memory (childBase base n + 2 * m * m) m r c +
          scheme.b rank row column • readBlock s.memory (base + 2 * n * n) n m row.val column.val r c) ∧
      (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
        (a < childBase base n + 2 * m * m ∨ childBase base n + 4 * m * m ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, final, hTrace, ht, hMeta, hUpdate, hMemory, hRegisters⟩ :=
    childTermSources_trace q R 1 row.val column.val n m base (childBase base n) rank.val coefficients
      (scheme.b rank row column) s hNm hN hRank hM hChild hBase hZero hCoefficients
      (coefficient_table_word_b scheme s.memory coefficients rank row column hTable)
      (parent_block_before_temp q n m base 1 row.val column.val hOrder (by decide) row.isLt column.isLt)
      (child_input_after_temp n m base 1 hNm)
      (coefficient_word_before_arena q R base coefficients n 1 rank row column (by decide) hTableBefore)
  refine ⟨ticks, final, hTrace, ht, hMeta, ?_, ?_, hRegisters⟩
  · simpa [childInputBase, parentInputBase] using hUpdate
  · intro a hTemp hChildOutside
    apply hMemory a hTemp
    rcases hChildOutside with hLeft | hRight
    · left; simpa [childInputBase] using hLeft
    · right
      have hEnd : childInputBase (childBase base n) m 1 + 2 * m * m = childBase base n + 4 * m * m := by
        unfold childInputBase
        ring
      simpa only [hEnd] using hRight
def outputBlockAddress (base n m row column : ℕ) : ℕ :=
  base + 4 * n * n + 2 * (row * m * n + column * m)

/-- One actual output-block update reuses the materialized child product. It
contains no recursive call and proves the child source matrix is unchanged. -/
theorem resumeTermSources_trace (q R row column n m base source rank coefficients : ℕ)
    (α : ℚ) (s : MachineState) (hNm : m ≤ n)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = source) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hWord : s.memory (coefficientWordAddress q R 2 row column rank coefficients) = (α : ℝ))
    (hBeforeSource : outputBlockAddress base n m row column + 2 * n * m ≤ source) :
    ∃ ticks final, ChainExecution (resumeTermSources q R row column) s ticks final ∧
      ticks ≤ 18 * m * m + 5 * m + 35 ∧ CoreMetadataFrame s final ∧
      (∀ r c : Fin m, readBlock final.memory (base + 4 * n * n) n m row column r c =
        readBlock s.memory (base + 4 * n * n) n m row column r c +
          α • readMatrix s.memory source m r c) ∧
      readMatrix final.memory source m = readMatrix s.memory source m ∧
      (∀ a, (∀ r < m, a < outputBlockAddress base n m row column + 2 * n * r ∨
        outputBlockAddress base n m row column + 2 * n * r + 2 * m ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  let loaded := coefficientLoadOutcome {s with pc := 0} q (coefficientOffset q R 2 row column)
  have hLoad := coefficientLoad_execute q (coefficientOffset q R 2 row column) {s with pc := 0} rfl
  change execute (coefficientLoadProgram q (coefficientOffset q R 2 row column)) 6 {s with pc := 0} = some loaded at hLoad
  have hLoadHalt : Halted (coefficientLoadProgram q (coefficientOffset q R 2 row column)) loaded := by
    simp [Halted, loaded, coefficientLoadOutcome, coefficientLoadProgram]
  have hLoadMeta : CoreMetadataFrame s loaded :=
    coefficientLoad_coreMetadata {s with pc := 0} q (coefficientOffset q R 2 row column)
  have hLoadedValue : loaded.registers 8 = (α : ℝ) := by
    change s.memory (s.indices 1023 + (s.indices 65 * (q * q) + coefficientOffset q R 2 row column)) = _
    rw [hCoefficients, hRank]
    have hAddress : coefficients + (rank * (q * q) + coefficientOffset q R 2 row column) =
        coefficientWordAddress q R 2 row column rank coefficients := by
      unfold coefficientWordAddress
      ring
    rw [hAddress]
    exact hWord
  let addressed := blockAddressOutcome {loaded with pc := 0} 17 1001 64 4 row column
  have hAddress := blockAddress_execute 17 1001 64 4 row column {loaded with pc := 0} rfl
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  change execute (blockAddressProgram 17 1001 64 4 row column) 12 {loaded with pc := 0} = some addressed at hAddress
  have hAddressHalt : Halted (blockAddressProgram 17 1001 64 4 row column) addressed := by
    simp [Halted, addressed, blockAddressOutcome, blockAddressProgram]
  have hAddressMeta : CoreMetadataFrame s addressed := coreMetadata_trans hLoadMeta
    (blockAddress_coreMetadata {loaded with pc := 0} 17 1001 64 4 row column (Or.inr rfl))
  have hAddressPointer : addressed.indices 17 = outputBlockAddress base n m row column := by
    simp [addressed, blockAddressOutcome, outputBlockAddress,
      (hLoadMeta 1001 (by decide)).trans hBase, (hLoadMeta 64 (by decide)).trans hN,
      (hLoadMeta 66 (by decide)).trans hM]
    ring
  have hAddressZero : addressed.indices 1011 = 0 := (hAddressMeta _ (by decide)).trans hZero
  let arguments := resumeAxpyArgumentsReady {addressed with pc := 0}
  have hArguments := resumeAxpySetup_execute {addressed with pc := 0} rfl hAddressZero
  change execute resumeAxpySetup 3 {addressed with pc := 0} = some arguments at hArguments
  have hArgumentsHalt : Halted resumeAxpySetup arguments := by
    simp [Halted, arguments, resumeAxpyArgumentsReady, resumeAxpySetup]
  have hArgumentsMeta : CoreMetadataFrame s arguments := coreMetadata_trans hAddressMeta
    (resumeAxpyArguments_coreMetadata {addressed with pc := 0})
  have hArgumentsM : arguments.indices 0 = m := by
    simpa [arguments, resumeAxpyArgumentsReady] using (hAddressMeta 66 (by decide)).trans hM
  have hArgumentsN : arguments.indices 20 = n := by
    simpa [arguments, resumeAxpyArgumentsReady] using (hAddressMeta 64 (by decide)).trans hN
  have hArgumentsSource : arguments.indices 16 = source := by
    simpa [arguments, resumeAxpyArgumentsReady] using (hAddressMeta 70 (by decide)).trans hSource
  have hArgumentsDestination : arguments.indices 17 = outputBlockAddress base n m row column := by
    simpa [arguments, resumeAxpyArgumentsReady] using hAddressPointer
  have hArgumentsValue : arguments.registers 8 = (α : ℝ) := hLoadedValue
  have hArgumentsMemory : arguments.memory = s.memory := rfl
  obtain ⟨axpyTicks, output, hAxpy, hAxpyHalt, hAxpyPC, hAxpyTicks, hWords, hMemory,
      hSourceMemory, hDimension, hSourceEnd, hDestinationEnd, hIndices, hRegisters⟩ :=
    NLARealWeightedBlockAxpy.blockAxpyProgram_correct m n source
      (outputBlockAddress base n m row column) {arguments with pc := 0}
      hNm (Or.inr hBeforeSource) rfl hArgumentsM hArgumentsN hArgumentsSource hArgumentsDestination
  have tail4 := ChainExecution.cons _ [] arguments output output axpyTicks 0 hAxpy hAxpyHalt (ChainExecution.nil output)
  have tail3 := ChainExecution.cons _ _ addressed _ _ _ _ hArguments hArgumentsHalt tail4
  have tail2 := ChainExecution.cons _ _ loaded _ _ _ _ hAddress hAddressHalt tail3
  have fullTrace := ChainExecution.cons _ _ s _ _ _ _ hLoad hLoadHalt tail2
  have hTrace : ChainExecution (resumeTermSources q R row column) s (axpyTicks + 25) output := by
    convert fullTrace using 1 <;> simp [resumeTermSources, coefficientOffset] <;> omega
  refine ⟨_, output, hTrace, by omega, coreMetadata_trans hArgumentsMeta (coreMetadata_of_high hIndices), ?_, ?_, ?_, ?_⟩
  · intro r c
    have hUpdate : readBlock output.memory (base + 4 * n * n) n m row column r c =
        readBlock s.memory (base + 4 * n * n) n m row column r c +
          ((α : ℝ) : ℂ) * readMatrix s.memory source m r c := by
      simpa only [readBlock, readMatrix, outputBlockAddress, NLARealWeightedBlockAxpy.complexWord,
        NLAMatrixBlockGather.complexWord, hArgumentsMemory, hArgumentsValue] using
        NLARealWeightedBlockAxpy.accumulated_complex_entries m n source
          (outputBlockAddress base n m row column) {arguments with pc := 0} output hWords r.val r.isLt c.val c.isLt
    rw [rational_complex_action] at hUpdate
    exact hUpdate
  · apply readMatrix_congr
    intro j hj
    simpa only [hArgumentsMemory] using hSourceMemory (source + j) (by omega) (by omega)
  · intro a ha
    simpa only [hArgumentsMemory] using hMemory a ha
  · intro i hi
    rw [hRegisters i (by omega)]
    change (Function.update s.registers 8 _) i = s.registers i
    rw [Function.update_of_ne (by omega : i ≠ 8)]

theorem output_block_before_child (q n m base row column : ℕ)
    (hOrder : n = q * m) (hRow : row < q) (hColumn : column < q) :
    outputBlockAddress base n m row column + 2 * n * m ≤ childBase base n := by
  have h := parent_block_before_temp q n m (base + 2 * n * n) 1 row column hOrder (by decide) hRow hColumn
  convert h using 1 <;> simp only [outputBlockAddress, inputBlockAddress, parentInputBase, tempBase, childBase] <;> ring

/-- Actual c-coefficient accumulation with all layout and table-word contracts
derived. The child product is an ordinary source array and is retained for the
remaining q² blocks; its identification with a product comes from recursion. -/
theorem resume_c_term_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (row column : Fin q) (s : MachineState)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hSource : s.indices 70 = childBase base n + 4 * m * m) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients) :
    ∃ ticks final, ChainExecution (resumeTermSources q R row.val column.val) s ticks final ∧
      ticks ≤ 18 * m * m + 5 * m + 35 ∧ CoreMetadataFrame s final ∧
      (∀ r c : Fin m, readBlock final.memory (base + 4 * n * n) n m row.val column.val r c =
        readBlock s.memory (base + 4 * n * n) n m row.val column.val r c +
          scheme.c rank row column • readMatrix s.memory (childBase base n + 4 * m * m) m r c) ∧
      readMatrix final.memory (childBase base n + 4 * m * m) m =
        readMatrix s.memory (childBase base n + 4 * m * m) m ∧
      (∀ a, (∀ r < m, a < outputBlockAddress base n m row.val column.val + 2 * n * r ∨
        outputBlockAddress base n m row.val column.val + 2 * n * r + 2 * m ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  apply resumeTermSources_trace q R row.val column.val n m base (childBase base n + 4 * m * m) rank.val coefficients
    (scheme.c rank row column) s hNm hN hRank hM hSource hBase hZero hCoefficients
    (coefficient_table_word_c scheme s.memory coefficients rank row column hTable)
  have h := output_block_before_child q n m base row.val column.val hOrder row.isLt column.isLt
  omega
theorem chainExecution_append {left right : List Program} {initial middle final : MachineState}
    {leftTicks rightTicks : ℕ} (hLeft : ChainExecution left initial leftTicks middle)
    (hRight : ChainExecution right middle rightTicks final) :
    ChainExecution (left ++ right) initial (leftTicks + rightTicks) final := by
  induction hLeft generalizing final rightTicks with
  | nil state => simpa using hRight
  | cons source rest input step output ticks tailTicks first halted tail ih =>
    have hTail := ih hRight
    simpa [Nat.add_assoc] using
      ChainExecution.cons source (rest ++ right) input step final ticks (tailTicks + rightTicks) first halted hTail

theorem readBlock_before_frame (left right : ℕ → ℝ) (base n m row column stop : ℕ) (hNm : m ≤ n)
    (hEnd : base + 2 * (row * m * n + column * m) + 2 * n * m ≤ stop)
    (hLow : ∀ a, a < stop → left a = right a) :
    readBlock left base n m row column = readBlock right base n m row column := by
  ext r c
  have hIndex : n * r.val + c.val < n * m := by
    calc
      n * r.val + c.val < n * r.val + n := Nat.add_lt_add_left (lt_of_lt_of_le c.isLt hNm) _
      _ = n * (r.val + 1) := by ring
      _ ≤ n * m := Nat.mul_le_mul_left n r.isLt
  let origin := base + 2 * (row * m * n + column * m)
  let index := n * r.val + c.val
  have hEven := hLow (origin + 2 * index) (by dsimp [origin, index]; nlinarith)
  have hOdd := hLow (origin + 2 * index + 1) (by dsimp [origin, index]; nlinarith)
  change Complex.mk (left (origin + 2 * index)) (left (origin + 2 * index + 1)) =
    Complex.mk (right (origin + 2 * index)) (right (origin + 2 * index + 1))
  rw [hEven, hOdd]

theorem two_region_frame_low (left right : ℕ → ℝ) (temp destination width : ℕ)
    (hOrder : temp ≤ destination)
    (hFrame : ∀ a, (a < temp ∨ temp + width ≤ a) →
      (a < destination ∨ destination + width ≤ a) → left a = right a) :
    ∀ a, a < temp → left a = right a := by
  intro a ha
  exact hFrame a (Or.inl ha) (Or.inl (by omega))

theorem two_region_frame_trans (a b c : ℕ → ℝ) (temp destination width : ℕ)
    (hAB : ∀ x, (x < temp ∨ temp + width ≤ x) →
      (x < destination ∨ destination + width ≤ x) → b x = a x)
    (hBC : ∀ x, (x < temp ∨ temp + width ≤ x) →
      (x < destination ∨ destination + width ≤ x) → c x = b x) :
    ∀ x, (x < temp ∨ temp + width ≤ x) →
      (x < destination ∨ destination + width ≤ x) → c x = a x := by
  intro x ht hd
  exact (hBC x ht hd).trans (hAB x ht hd)

theorem input_words_preserved (q R base coefficients n side : ℕ) (rank : Fin R)
    (weight : Fin q → Fin q → ℚ) (left right : ℕ → ℝ) (hSide : side ≤ 2)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (hLow : ∀ a, a < tempBase base n → left a = right a)
    (hWords : ∀ i j : Fin q,
      right (coefficientWordAddress q R side i.val j.val rank.val coefficients) = (weight i j : ℝ)) :
    ∀ i j : Fin q, left (coefficientWordAddress q R side i.val j.val rank.val coefficients) = (weight i j : ℝ) := by
  intro i j
  exact (hLow _ (coefficient_word_before_arena q R base coefficients n side rank i j hSide hTableBefore)).trans (hWords i j)

theorem input_blocks_preserved (q n m base side : ℕ) (left right : ℕ → ℝ)
    (hNm : m ≤ n) (hOrder : n = q * m) (hSide : side ≤ 1)
    (hLow : ∀ a, a < tempBase base n → left a = right a) :
    ∀ i j : Fin q, readBlock left (parentInputBase base n side) n m i.val j.val =
      readBlock right (parentInputBase base n side) n m i.val j.val := by
  intro i j
  apply readBlock_before_frame left right (parentInputBase base n side) n m i.val j.val (tempBase base n) hNm
  · exact parent_block_before_temp q n m base side i.val j.val hOrder hSide i.isLt j.isLt
  · exact hLow

theorem readMatrix_two_region_frame (left right : ℕ → ℝ) (target n temp destination width : ℕ)
    (hTemp : target + 2 * n * n ≤ temp ∨ temp + width ≤ target)
    (hDestination : target + 2 * n * n ≤ destination ∨ destination + width ≤ target)
    (hFrame : ∀ a, (a < temp ∨ temp + width ≤ a) →
      (a < destination ∨ destination + width ≤ a) → left a = right a) :
    readMatrix left target n = readMatrix right target n := by
  apply readMatrix_congr
  intro j hj
  apply hFrame (target + j)
  · rcases hTemp with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  · rcases hDestination with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
def inputFoldSources (q R side : ℕ) (positions : List (Fin q × Fin q)) : List Program :=
  positions.flatMap (fun p => childTermSources q R side p.1.val p.2.val)

def inputFoldValue {q : ℕ} (weight : Fin q → Fin q → ℚ) (memory : ℕ → ℝ)
    (base n m side : ℕ) (positions : List (Fin q × Fin q)) (r c : Fin m) : ℂ :=
  (positions.map (fun p => weight p.1 p.2 •
    readBlock memory (parentInputBase base n side) n m p.1.val p.2.val r c)).sum

theorem inputFoldValue_cons {q : ℕ} (weight : Fin q → Fin q → ℚ) (memory : ℕ → ℝ)
    (base n m side : ℕ) (p : Fin q × Fin q) (positions : List (Fin q × Fin q)) (r c : Fin m) :
    inputFoldValue weight memory base n m side (p :: positions) r c =
      weight p.1 p.2 • readBlock memory (parentInputBase base n side) n m p.1.val p.2.val r c +
        inputFoldValue weight memory base n m side positions r c := by
  simp [inputFoldValue]

theorem inputFoldValue_congr {q : ℕ} (weight : Fin q → Fin q → ℚ) (left right : ℕ → ℝ)
    (base n m side : ℕ) (positions : List (Fin q × Fin q))
    (hBlocks : ∀ i j : Fin q, readBlock left (parentInputBase base n side) n m i.val j.val =
      readBlock right (parentInputBase base n side) n m i.val j.val) (r c : Fin m) :
    inputFoldValue weight left base n m side positions r c = inputFoldValue weight right base n m side positions r c := by
  have hFunctions : (fun p : Fin q × Fin q => weight p.1 p.2 •
      readBlock left (parentInputBase base n side) n m p.1.val p.2.val r c) =
      (fun p : Fin q × Fin q => weight p.1 p.2 •
        readBlock right (parentInputBase base n side) n m p.1.val p.2.val r c) := by
    funext p
    rw [hBlocks p.1 p.2]
  unfold inputFoldValue
  rw [hFunctions]

/-- Finite input-block assembly constructs an actual concatenated execution.
Every coefficient is read from ordinary words; all parent blocks and remaining
coefficient words are preserved below the scratch arena at each step. -/
theorem inputFoldSources_trace (q R n m base coefficients side : ℕ) (rank : Fin R)
    (weight : Fin q → Fin q → ℚ) (positions : List (Fin q × Fin q))
    (hNm : m ≤ n) (hOrder : n = q * m) (hSide : side ≤ 1)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    ∀ s : MachineState,
      s.indices 64 = n → s.indices 65 = rank.val → s.indices 66 = m →
      s.indices 70 = childBase base n → s.indices 1001 = base → s.indices 1011 = 0 →
      s.indices 1023 = coefficients →
      (∀ i j : Fin q, s.memory (coefficientWordAddress q R side i.val j.val rank.val coefficients) = (weight i j : ℝ)) →
      ∃ ticks final, ChainExecution (inputFoldSources q R side positions) s ticks final ∧
        ticks ≤ positions.length * (59 * (m * m + 1) + 67) ∧ CoreMetadataFrame s final ∧
        (∀ r c : Fin m, readMatrix final.memory (childInputBase (childBase base n) m side) m r c =
          readMatrix s.memory (childInputBase (childBase base n) m side) m r c +
            inputFoldValue weight s.memory base n m side positions r c) ∧
        (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
          (a < childInputBase (childBase base n) m side ∨ childInputBase (childBase base n) m side + 2 * m * m ≤ a) →
            final.memory a = s.memory a) ∧
        (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  induction positions with
  | nil =>
    intro s hN hRank hM hChild hBase hZero hCoefficients hWords
    refine ⟨0, s, ?_, by simp, coreMetadata_refl s, ?_, ?_, ?_⟩
    · exact ChainExecution.nil s
    · intro r c; simp [inputFoldValue]
    · intro a ht hd; rfl
    · intro i hi; rfl
  | cons p rest ih =>
    intro s hN hRank hM hChild hBase hZero hCoefficients hWords
    have hChildAfter := child_input_after_temp n m base side hNm
    obtain ⟨headTicks, middle, hHead, hHeadTicks, hHeadMeta, hHeadUpdate, hHeadMemory, hHeadRegisters⟩ :=
      childTermSources_trace q R side p.1.val p.2.val n m base (childBase base n) rank.val coefficients
        (weight p.1 p.2) s hNm hN hRank hM hChild hBase hZero hCoefficients (hWords p.1 p.2)
        (parent_block_before_temp q n m base side p.1.val p.2.val hOrder hSide p.1.isLt p.2.isLt)
        hChildAfter (coefficient_word_before_arena q R base coefficients n side rank p.1 p.2 (by omega) hTableBefore)
    have hLow : ∀ a, a < tempBase base n → middle.memory a = s.memory a :=
      two_region_frame_low middle.memory s.memory (tempBase base n)
        (childInputBase (childBase base n) m side) (2 * m * m) (by omega) hHeadMemory
    have hMiddleWords := input_words_preserved q R base coefficients n side rank weight middle.memory s.memory
      (by omega) hTableBefore hLow hWords
    obtain ⟨tailTicks, final, hTail, hTailTicks, hTailMeta, hTailUpdate, hTailMemory, hTailRegisters⟩ :=
      ih middle ((hHeadMeta 64 (by decide)).trans hN) ((hHeadMeta 65 (by decide)).trans hRank)
        ((hHeadMeta 66 (by decide)).trans hM) ((hHeadMeta 70 (by decide)).trans hChild)
        ((hHeadMeta 1001 (by decide)).trans hBase) ((hHeadMeta 1011 (by decide)).trans hZero)
        ((hHeadMeta 1023 (by decide)).trans hCoefficients) hMiddleWords
    have hAllBlocks := input_blocks_preserved q n m base side middle.memory s.memory hNm hOrder hSide hLow
    have hTrace : ChainExecution (inputFoldSources q R side (p :: rest)) s (headTicks + tailTicks) final := by
      exact chainExecution_append hHead hTail
    refine ⟨_, final, hTrace, ?_, coreMetadata_trans hHeadMeta hTailMeta, ?_, ?_, ?_⟩
    · calc
        headTicks + tailTicks ≤ (59 * (m * m + 1) + 67) + rest.length * (59 * (m * m + 1) + 67) :=
          Nat.add_le_add hHeadTicks hTailTicks
        _ = (p :: rest).length * (59 * (m * m + 1) + 67) := by simp; ring
    · intro r c
      rw [hTailUpdate r c, hHeadUpdate r c,
        inputFoldValue_congr weight middle.memory s.memory base n m side rest hAllBlocks r c,
        inputFoldValue_cons]
      exact add_assoc _ _ _
    · exact two_region_frame_trans s.memory middle.memory final.memory (tempBase base n)
        (childInputBase (childBase base n) m side) (2 * m * m) hHeadMemory hTailMemory
    · intro i hi
      exact (hTailRegisters i hi).trans (hHeadRegisters i hi)
def inputPositions (q : ℕ) : List (Fin q × Fin q) :=
  (List.finRange q).flatMap (fun row => (List.finRange q).map (fun column => (row, column)))

theorem inputPositions_length (q : ℕ) : (inputPositions q).length = q * q := by
  have hRows : ∀ rows : List (Fin q),
      (rows.flatMap (fun row => (List.finRange q).map (fun column => (row, column)))).length = rows.length * q := by
    intro rows
    induction rows with
    | nil => simp
    | cons row rest ih => simp [ih, Nat.add_mul, Nat.add_comm]
  simpa [inputPositions] using hRows (List.finRange q)

theorem inputFoldSources_full (q R side : ℕ) :
    inputFoldSources q R side (inputPositions q) = fixedBlockSources q (childTermSources q R side) := by
  simp only [inputFoldSources, inputPositions, fixedBlockSources, List.flatMap_assoc]
  apply congrArg (fun f : Fin q → List Program => (List.finRange q).flatMap f)
  funext row
  generalize hColumns : List.finRange q = columns
  clear hColumns
  induction columns with
  | nil => rfl
  | cons column rest ih => simp [ih]

theorem list_sum_flatMap_eq {α β : Type*} [AddMonoid β] (xs : List α) (f : α → List β) :
    (xs.flatMap f).sum = (xs.map (fun x => (f x).sum)).sum := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [ih]
theorem inputFoldValue_full {q : ℕ} (weight : Fin q → Fin q → ℚ) (memory : ℕ → ℝ)
    (base n m side : ℕ) (r c : Fin m) :
    inputFoldValue weight memory base n m side (inputPositions q) r c =
      ∑ i : Fin q, ∑ j : Fin q,
        weight i j • readBlock memory (parentInputBase base n side) n m i.val j.val r c := by
  simp only [inputFoldValue, inputPositions, List.map_flatMap, List.map_map, Function.comp_def]
  rw [list_sum_flatMap_eq]
  simp_rw [← Fin.sum_univ_def]

def inputBlocks {q : ℕ} (memory : ℕ → ℝ) (base n m side : ℕ) :
    Matrix (Fin q) (Fin q) (Matrix (Fin m) (Fin m) ℂ) :=
  fun i j => readBlock memory (parentInputBase base n side) n m i.val j.val

theorem inputFoldValue_left {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (rank : Fin R) (memory : ℕ → ℝ) (base n m : ℕ) (r c : Fin m) :
    inputFoldValue (scheme.a rank) memory base n m 0 (inputPositions q) r c =
      NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks memory base n m 0) r c := by
  rw [inputFoldValue_full]
  simp [NLAFixedRankMatrix.leftLinear, inputBlocks, Matrix.sum_apply, Matrix.smul_apply]

theorem inputFoldValue_right {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (rank : Fin R) (memory : ℕ → ℝ) (base n m : ℕ) (r c : Fin m) :
    inputFoldValue (scheme.b rank) memory base n m 1 (inputPositions q) r c =
      NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks memory base n m 1) r c := by
  rw [inputFoldValue_full]
  simp [NLAFixedRankMatrix.rightLinear, inputBlocks, Matrix.sum_apply, Matrix.smul_apply]

theorem input_fold_clock_in_parent_order (q n m : ℕ) (hOrder : n = q * m) :
    q * q * (59 * (m * m + 1) + 67) = 59 * n * n + 126 * q * q := by
  rw [hOrder]
  ring
/-- The canonical q² traversal is the actual fixed input-form code, with an
ordinary-memory matrix equality and its clock expressed in the parent order. -/
theorem input_full_fold_trace (q R n m base coefficients side : ℕ) (rank : Fin R)
    (weight : Fin q → Fin q → ℚ) (s : MachineState)
    (hNm : m ≤ n) (hOrder : n = q * m) (hSide : side ≤ 1)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hChild : s.indices 70 = childBase base n) (hBase : s.indices 1001 = base)
    (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hWords : ∀ i j : Fin q, s.memory (coefficientWordAddress q R side i.val j.val rank.val coefficients) = (weight i j : ℝ)) :
    ∃ ticks final, ChainExecution (fixedBlockSources q (childTermSources q R side)) s ticks final ∧
      ticks ≤ 59 * n * n + 126 * q * q ∧ CoreMetadataFrame s final ∧
      readMatrix final.memory (childInputBase (childBase base n) m side) m =
        readMatrix s.memory (childInputBase (childBase base n) m side) m +
          (∑ i : Fin q, ∑ j : Fin q, weight i j • inputBlocks s.memory base n m side i j) ∧
      (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
        (a < childInputBase (childBase base n) m side ∨ childInputBase (childBase base n) m side + 2 * m * m ≤ a) →
          final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, final, hTrace, ht, hMeta, hUpdate, hMemory, hRegisters⟩ :=
    inputFoldSources_trace q R n m base coefficients side rank weight (inputPositions q)
      hNm hOrder hSide hTableBefore s hN hRank hM hChild hBase hZero hCoefficients hWords
  rw [inputFoldSources_full] at hTrace
  rw [inputPositions_length, input_fold_clock_in_parent_order q n m hOrder] at ht
  refine ⟨ticks, final, hTrace, ht, hMeta, ?_, hMemory, hRegisters⟩
  ext r c
  rw [hUpdate r c, inputFoldValue_full]
  simp [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, inputBlocks]
theorem combined_input_region_outside (child m a : ℕ)
    (h : a < child ∨ child + 4 * m * m ≤ a) :
    (a < childInputBase child m 0 ∨ childInputBase child m 0 + 2 * m * m ≤ a) ∧
      (a < childInputBase child m 1 ∨ childInputBase child m 1 + 2 * m * m ≤ a) := by
  constructor
  · rcases h with h | h
    · left; simpa [childInputBase] using h
    · right; simp only [childInputBase, Nat.zero_mul, Nat.mul_zero, Nat.add_zero]; nlinarith
  · rcases h with h | h
    · left; simp only [childInputBase, Nat.mul_one]; nlinarith
    · right; simp only [childInputBase, Nat.mul_one]; nlinarith
/-- Both child inputs are actually zeroed and assembled from the parent's
ordinary matrix words and the initialized fixed rational scheme. The resulting
left/right linear forms are conclusions, not prepared input witnesses. -/
theorem form_child_inputs_trace {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (s : MachineState)
    (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hBase : s.indices 1001 = base) (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    ∃ ticks final, ChainExecution (preCallSources q R) s ticks final ∧
      ticks ≤ 118 * n * n + 16 * m * m + 252 * q * q + 24 ∧
      final.indices 70 = childBase base n ∧
      readMatrix final.memory (childBase base n) m =
        NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) ∧
      readMatrix final.memory (childBase base n + 2 * m * m) m =
        NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks s.memory base n m 1) ∧
      (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
        (a < childBase base n ∨ childBase base n + 4 * m * m ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, i = 64 ∨ i = 65 ∨ i = 66 ∨ 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨clearTicks, cleared, hClear, hClearTicks, hClearChild, hClearA, hClearB,
      hClearMemory, hClearIndices, hClearRegisters⟩ := childBufferSources_trace n m base s hN hM hBase hZero
  change readMatrix cleared.memory (childBase base n) m = 0 at hClearA
  change readMatrix cleared.memory (childBase base n + 2 * m * m) m = 0 at hClearB
  have hTempChild : tempBase base n ≤ childBase base n := by
    unfold tempBase childBase
    nlinarith only [Nat.zero_le (n * n)]
  have hClearLow : ∀ a, a < tempBase base n → cleared.memory a = s.memory a := by
    intro a ha
    exact hClearMemory a (Or.inl (lt_of_lt_of_le ha hTempChild))
  have hWordsA : ∀ i j : Fin q,
      cleared.memory (coefficientWordAddress q R 0 i.val j.val rank.val coefficients) = (scheme.a rank i j : ℝ) := by
    intro i j
    exact (hClearLow _ (coefficient_word_before_arena q R base coefficients n 0 rank i j (by decide) hTableBefore)).trans
      (coefficient_table_word_a scheme s.memory coefficients rank i j hTable)
  have hClearN : cleared.indices 64 = n := (hClearIndices _ (by decide)).trans hN
  have hClearRank : cleared.indices 65 = rank.val := (hClearIndices _ (by decide)).trans hRank
  have hClearM : cleared.indices 66 = m := (hClearIndices _ (by decide)).trans hM
  have hClearBase : cleared.indices 1001 = base := (hClearIndices _ (by decide)).trans hBase
  have hClearZero : cleared.indices 1011 = 0 := (hClearIndices _ (by decide)).trans hZero
  have hClearCoefficients : cleared.indices 1023 = coefficients := (hClearIndices _ (by decide)).trans hCoefficients
  obtain ⟨aTicks, aResult, hATrace, hATicks, hAMeta, hAUpdate, hAMemory, hARegisters⟩ :=
    input_full_fold_trace q R n m base coefficients 0 rank (scheme.a rank) cleared hNm hOrder (by decide)
      hTableBefore hClearN hClearRank hClearM hClearChild hClearBase hClearZero hClearCoefficients hWordsA
  have hInputsClearA : inputBlocks (q := q) cleared.memory base n m 0 = inputBlocks s.memory base n m 0 := by
    funext i j
    exact input_blocks_preserved q n m base 0 cleared.memory s.memory hNm hOrder (by decide) hClearLow i j
  have hAComplete : readMatrix aResult.memory (childBase base n) m =
      NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) := by
    simpa only [childInputBase, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, hClearA, hInputsClearA,
      zero_add, NLAFixedRankMatrix.leftLinear] using hAUpdate
  have hATempOrder := child_input_after_temp n m base 0 hNm
  have hALow : ∀ a, a < tempBase base n → aResult.memory a = cleared.memory a :=
    two_region_frame_low aResult.memory cleared.memory (tempBase base n)
      (childInputBase (childBase base n) m 0) (2 * m * m) (by omega) hAMemory
  have hALowOriginal : ∀ a, a < tempBase base n → aResult.memory a = s.memory a := by
    intro a ha
    exact (hALow a ha).trans (hClearLow a ha)
  have hOldB : readMatrix aResult.memory (childInputBase (childBase base n) m 1) m = 0 := by
    have h := readMatrix_two_region_frame aResult.memory cleared.memory
      (childInputBase (childBase base n) m 1) m (tempBase base n)
      (childInputBase (childBase base n) m 0) (2 * m * m)
      (Or.inr (child_input_after_temp n m base 1 hNm)) (Or.inr (by simp [childInputBase])) hAMemory
    exact h.trans (by simpa [childInputBase] using hClearB)
  have hWordsB : ∀ i j : Fin q,
      aResult.memory (coefficientWordAddress q R 1 i.val j.val rank.val coefficients) = (scheme.b rank i j : ℝ) := by
    intro i j
    exact (hALowOriginal _ (coefficient_word_before_arena q R base coefficients n 1 rank i j (by decide) hTableBefore)).trans
      (coefficient_table_word_b scheme s.memory coefficients rank i j hTable)
  obtain ⟨bTicks, bResult, hBTrace, hBTicks, hBMeta, hBUpdate, hBMemory, hBRegisters⟩ :=
    input_full_fold_trace q R n m base coefficients 1 rank (scheme.b rank) aResult hNm hOrder (by decide)
      hTableBefore ((hAMeta 64 (by decide)).trans hClearN) ((hAMeta 65 (by decide)).trans hClearRank)
      ((hAMeta 66 (by decide)).trans hClearM) ((hAMeta 70 (by decide)).trans hClearChild)
      ((hAMeta 1001 (by decide)).trans hClearBase) ((hAMeta 1011 (by decide)).trans hClearZero)
      ((hAMeta 1023 (by decide)).trans hClearCoefficients) hWordsB
  have hInputsMiddleB : inputBlocks (q := q) aResult.memory base n m 1 = inputBlocks s.memory base n m 1 := by
    funext i j
    exact input_blocks_preserved q n m base 1 aResult.memory s.memory hNm hOrder (by decide) hALowOriginal i j
  have hBComplete : readMatrix bResult.memory (childBase base n + 2 * m * m) m =
      NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks s.memory base n m 1) := by
    have h := hBUpdate
    rw [hOldB, hInputsMiddleB, zero_add] at h
    simpa only [childInputBase, Nat.mul_one, NLAFixedRankMatrix.rightLinear] using h
  have hAFinal : readMatrix bResult.memory (childBase base n) m =
      NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) := by
    have h := readMatrix_two_region_frame bResult.memory aResult.memory (childBase base n) m
      (tempBase base n) (childInputBase (childBase base n) m 1) (2 * m * m)
      (Or.inr (by simpa [childInputBase] using child_input_after_temp n m base 0 hNm))
      (Or.inl (by simp [childInputBase])) hBMemory
    exact h.trans hAComplete
  have hTrace : ChainExecution (preCallSources q R) s (clearTicks + aTicks + bTicks) bResult := by
    exact chainExecution_append (chainExecution_append hClear hATrace) hBTrace
  refine ⟨_, bResult, hTrace, by nlinarith, ?_, hAFinal, hBComplete, ?_, ?_, ?_⟩
  · exact (hBMeta 70 (by decide)).trans ((hAMeta 70 (by decide)).trans hClearChild)
  · intro a hTemp hChildOutside
    obtain ⟨hOutsideA, hOutsideB⟩ := combined_input_region_outside (childBase base n) m a hChildOutside
    exact (hBMemory a hTemp hOutsideB).trans ((hAMemory a hTemp hOutsideA).trans (hClearMemory a hChildOutside))
  · intro i hi
    exact (hBMeta i (by omega)).trans ((hAMeta i (by omega)).trans (hClearIndices i hi))
  · intro i hi
    exact (hBRegisters i hi).trans ((hARegisters i hi).trans (hClearRegisters i (by omega)))
theorem core_form_child_inputs_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients : ℕ) (rank : Fin R) (s : MachineState)
    (hpc : s.pc = coreLabel q R 4) (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hBase : s.indices 1001 = base) (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hTable : CoefficientTable scheme s.memory coefficients)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧
      final.pc = coreLabel q R 4 + (216 * q * q + 27) ∧
      ticks ≤ 118 * n * n + 16 * m * m + 252 * q * q + 24 ∧
      final.indices 70 = childBase base n ∧
      readMatrix final.memory (childBase base n) m =
        NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) ∧
      readMatrix final.memory (childBase base n + 2 * m * m) m =
        NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks s.memory base n m 1) ∧
      (∀ a, (a < tempBase base n ∨ tempBase base n + 2 * m * m ≤ a) →
        (a < childBase base n ∨ childBase base n + 4 * m * m ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, i = 64 ∨ i = 65 ∨ i = 66 ∨ 74 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks, result, hTrace, ht, hChild, hA, hB, hMemory, hIndices, hRegisters⟩ :=
    form_child_inputs_trace scheme n m base coefficients rank s hNm hOrder hN hRank hM hBase hZero hCoefficients hTable hTableBefore
  obtain ⟨before, after, hProgram, hLength⟩ := assemble_fragment (coreParts q R) 4
    (by simp [coreParts_length])
  have hPart : (coreParts q R)[4]'(by simp [coreParts_length]) = chainFragment (prepareSources q R) 0 := rfl
  rw [hPart] at hProgram
  change coreProgram q R = before ++ chainCode (prepareSources q R) (coreLabel q R 4) (coreLabel q R 0) ++ after at hProgram
  change before.length = coreLabel q R 4 at hLength
  rw [← hLength, prepareSources_call_split,
    chainCode_append_right (preCallSources q R) callSources (by simp [callSources])] at hProgram
  let suffix := chainCode callSources (before.length + programSize (preCallSources q R)) (coreLabel q R 0) ++ after
  have hWhole : coreProgram q R = before ++
      chainCode (preCallSources q R) before.length (before.length + programSize (preCallSources q R)) ++ suffix := by
    simpa [suffix, List.append_assoc] using hProgram
  have he := chainExecution_compile hTrace before suffix (before.length + programSize (preCallSources q R))
  have hNonempty : preCallSources q R ≠ [] := by simp [preCallSources, childBufferSources]
  simp only [if_neg hNonempty] at he
  rw [← hWhole] at he
  have hStart : {s with pc := before.length} = s := by rw [hLength, ← hpc]
  rw [hStart] at he
  refine ⟨ticks, {result with pc := before.length + programSize (preCallSources q R)}, he, ?_, ht, hChild, hA, hB,
    hMemory, hIndices, hRegisters⟩
  change before.length + programSize (preCallSources q R) = _
  rw [hLength, preCallSources_size]

theorem coefficient_table_preserved_low {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (base coefficients n : ℕ) (left right : ℕ → ℝ)
    (hLow : ∀ a, a < tempBase base n → left a = right a)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base)
    (hTable : CoefficientTable scheme right coefficients) : CoefficientTable scheme left coefficients := by
  intro rank row column
  have hA : coefficients + (rank.val * q * q + row.val * q + column.val) < tempBase base n := by
    convert coefficient_word_before_arena q R base coefficients n 0 rank row column (by decide) hTableBefore using 1 <;>
      simp only [coefficientWordAddress, coefficientOffset] <;> ring
  have hB : coefficients + (R * q * q + (rank.val * q * q + row.val * q + column.val)) < tempBase base n := by
    convert coefficient_word_before_arena q R base coefficients n 1 rank row column (by decide) hTableBefore using 1 <;>
      simp only [coefficientWordAddress, coefficientOffset] <;> ring
  have hC : coefficients + (2 * (R * q * q) + (rank.val * q * q + row.val * q + column.val)) < tempBase base n := by
    convert coefficient_word_before_arena q R base coefficients n 2 rank row column (by decide) hTableBefore using 1 <;>
      simp only [coefficientWordAddress, coefficientOffset] <;> ring
  exact ⟨(hLow _ hA).trans (hTable rank row column).1,
    (hLow _ hB).trans (hTable rank row column).2.1,
    (hLow _ hC).trans (hTable rank row column).2.2⟩
/-- Complete actual preparation/descent: child matrix inputs are conclusions
of ordinary-memory execution. The only layout obligation for the saved frame
is that the actual stack lies beyond this node's arena. -/
theorem core_prepare_call_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (n m base coefficients cursor : ℕ) (rank : Fin R) (s : MachineState)
    (hpc : s.pc = coreLabel q R 4) (hNm : m ≤ n) (hOrder : n = q * m)
    (hN : s.indices 64 = n) (hRank : s.indices 65 = rank.val) (hM : s.indices 66 = m)
    (hBase : s.indices 1001 = base) (hZero : s.indices 1011 = 0) (hCoefficients : s.indices 1023 = coefficients)
    (hCursor : s.indices 1000 = cursor) (hStackAfter : arenaEnd base n ≤ cursor)
    (hTable : CoefficientTable scheme s.memory coefficients)
    (hTableBefore : coefficients + 3 * (R * q * q) ≤ base) :
    ∃ ticks final, execute (coreProgram q R) ticks s = some final ∧ final.pc = coreLabel q R 0 ∧
      ticks ≤ 118 * n * n + 16 * m * m + 252 * q * q + 46 ∧
      final.indices 64 = m ∧ final.indices 65 = rank.val ∧ final.indices 66 = m ∧
      final.indices 1001 = childBase base n ∧ final.indices 1000 = cursor + 3 ∧
      final.memory cursor = (n : ℝ) ∧ final.memory (cursor + 1) = (rank.val : ℝ) ∧
      final.memory (cursor + 2) = (m : ℝ) ∧
      readMatrix final.memory (childBase base n) m =
        NLAFixedRankMatrix.leftLinear scheme rank (inputBlocks s.memory base n m 0) ∧
      readMatrix final.memory (childBase base n + 2 * m * m) m =
        NLAFixedRankMatrix.rightLinear scheme rank (inputBlocks s.memory base n m 1) ∧
      CoefficientTable scheme final.memory coefficients ∧
      (∀ a, a < tempBase base n → final.memory a = s.memory a) ∧
      (∀ a, arenaEnd base n ≤ a → (a < cursor ∨ cursor + 3 ≤ a) → final.memory a = s.memory a) ∧
      (∀ i, 74 ≤ i → i ≠ 1000 → i ≠ 1001 → final.indices i = s.indices i) ∧
      (∀ i, 9 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨formTicks, formed, hForm, hFormPC, hFormTicks, hFormChild, hFormA, hFormB,
      hFormMemory, hFormIndices, hFormRegisters⟩ := core_form_child_inputs_execute scheme n m base coefficients rank s
    hpc hNm hOrder hN hRank hM hBase hZero hCoefficients hTable hTableBefore
  obtain ⟨entered, hCall, hCallPC, hCallCursor, hCallBase, hCallN, hCallRank, hCallM,
      hSavedN, hSavedRank, hSavedM, hCallMemory, hCallIndices, hCallRegisters⟩ :=
    core_call_execute q R n rank.val m cursor (childBase base n) formed hFormPC
      ((hFormIndices 64 (by decide)).trans hN) ((hFormIndices 65 (by decide)).trans hRank)
      ((hFormIndices 66 (by decide)).trans hM) ((hFormIndices 1000 (by decide)).trans hCursor)
      hFormChild ((hFormIndices 1011 (by decide)).trans hZero)
  have hArrayEnd : childBase base n + 4 * m * m ≤ cursor := by
    have hSquare := Nat.mul_self_le_mul_self hNm
    have hInside : childBase base n + 4 * m * m ≤ arenaEnd base n := by
      unfold childBase arenaEnd
      nlinarith only [hSquare, Nat.zero_le (n * n)]
    exact hInside.trans hStackAfter
  have hChildA : readMatrix entered.memory (childBase base n) m = readMatrix formed.memory (childBase base n) m := by
    apply readMatrix_congr
    intro j hj
    exact hCallMemory _ (Or.inl (by nlinarith only [hArrayEnd, hj]))
  have hChildB : readMatrix entered.memory (childBase base n + 2 * m * m) m =
      readMatrix formed.memory (childBase base n + 2 * m * m) m := by
    apply readMatrix_congr
    intro j hj
    exact hCallMemory _ (Or.inl (by nlinarith only [hArrayEnd, hj]))
  have hTempChild : tempBase base n ≤ childBase base n := by unfold tempBase childBase; nlinarith
  have hTempCursor : tempBase base n ≤ cursor := by
    have hInside : tempBase base n ≤ arenaEnd base n := by
      unfold tempBase arenaEnd
      nlinarith only [Nat.zero_le (n * n)]
    exact hInside.trans hStackAfter
  have hLow : ∀ a, a < tempBase base n → entered.memory a = s.memory a := by
    intro a ha
    exact (hCallMemory a (Or.inl (lt_of_lt_of_le ha hTempCursor))).trans
      (hFormMemory a (Or.inl ha) (Or.inl (lt_of_lt_of_le ha hTempChild)))
  refine ⟨formTicks + 22, entered, ?_, hCallPC, by omega, hCallN, hCallRank, hCallM,
    hCallBase, hCallCursor, hSavedN, hSavedRank, hSavedM, hChildA.trans hFormA, hChildB.trans hFormB,
    coefficient_table_preserved_low scheme base coefficients n entered.memory s.memory hLow hTableBefore hTable,
    hLow, ?_, ?_, ?_⟩
  · rw [execute_add, hForm, Option.bind_some]
    exact hCall
  · intro a hAfter hStackOutside
    apply (hCallMemory a hStackOutside).trans
    apply hFormMemory a
    · right
      have hSquare := Nat.mul_self_le_mul_self hNm
      change base + 6 * n * n + 2 * m * m ≤ a
      change base + 16 * n * n ≤ a at hAfter
      nlinarith only [hAfter, hSquare, Nat.zero_le (n * n)]
    · right
      have hSquare := Nat.mul_self_le_mul_self hNm
      change base + 8 * n * n + 4 * m * m ≤ a
      change base + 16 * n * n ≤ a at hAfter
      nlinarith only [hAfter, hSquare, Nat.zero_le (n * n)]
  · intro i hi h1000 h1001
    exact (hCallIndices i hi h1000 h1001).trans (hFormIndices i (by omega))
  · intro i hi
    exact (hCallRegisters i (by omega)).trans (hFormRegisters i hi)
end NLAMatrixLinearForms
