module

public import SpectralRegularisation.Implementation.MatrixBlockGatherWork
public import SpectralRegularisation.Implementation.RealWeightedBlockAxpyWork
public import SpectralRegularisation.Implementation.MemoryZeroWork
public import SpectralRegularisation.Implementation.FixedRankMatrixRecursionWork

@[expose] public section

noncomputable section

namespace NLAMatrixMemoryRefinement

open DeterministicSpectralRegularisation

/-- Ordinary row-major interleaved complex words, with no array-evaluation oracle. -/
def readMatrix (memory : ℕ → ℝ) (base n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun r c => NLAMatrixBlockGather.complexWord memory base (n * r.val + c.val)

def readBlock (memory : ℕ → ℝ) (base n m row column : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  fun r c => NLAMatrixBlockGather.complexWord memory
    (base + 2 * (row * m * n + column * m)) (n * r.val + c.val)

theorem rowMajor_lt (n r c : ℕ) (hr : r < n) (hc : c < n) : n * r + c < n * n := by
  calc
    n * r + c < n * r + n := Nat.add_lt_add_left hc _
    _ = n * (r + 1) := by ring
    _ ≤ n * n := Nat.mul_le_mul_left n hr

theorem readBlock_word_address (memory : ℕ → ℝ) (base n m row column : ℕ) (r c : Fin m) :
    readBlock memory base n m row column r c =
      NLAMatrixBlockGather.complexWord memory base
        (n * (row * m + r.val) + column * m + c.val) := by
  unfold readBlock NLAMatrixBlockGather.complexWord
  congr 1 <;> congr 1 <;> ring

/-- The actual address layout agrees with the explicit radix product indexing. -/
theorem readBlock_parent (memory : ℕ → ℝ) (base q m : ℕ)
    (row column : Fin q) (r c : Fin m) :
    readBlock memory base (q * m) m row.val column.val r c =
      readMatrix memory base (q * m)
        (finProdFinEquiv (row, r)) (finProdFinEquiv (column, c)) := by
  rw [readBlock_word_address]
  unfold readMatrix
  congr 1
  change q * m * (row.val * m + r.val) + column.val * m + c.val =
    q * m * (r.val + m * row.val) + (c.val + m * column.val)
  ring

theorem readMatrix_zero (memory : ℕ → ℝ) (base n : ℕ)
    (hWords : ∀ j < 2 * n * n, memory (base + j) = 0) :
    readMatrix memory base n = 0 := by
  ext r c
  have hIndex := rowMajor_lt n r.val c.val r.isLt c.isLt
  change Complex.mk (memory (base + 2 * (n * r.val + c.val)))
    (memory (base + 2 * (n * r.val + c.val) + 1)) = 0
  rw [hWords _ (by nlinarith)]
  have hOdd : base + 2 * (n * r.val + c.val) + 1 = base + (2 * (n * r.val + c.val) + 1) := by omega
  rw [hOdd, hWords _ (by nlinarith)]
  rfl

/-- The gathered dense matrix is proved from the actual input memory words.
The caller-supplied first-block pointer is checked against ordinary Nat address
arithmetic; the uniform scheduler separately executes that arithmetic. -/
theorem gather_block_correct (m n base row column destination : ℕ) (initial : MachineState)
    (hNm : m ≤ n)
    (hSeparate : destination + 2 * m * m ≤ base + 2 * (row * m * n + column * m) ∨
      base + 2 * (row * m * n + column * m) + 2 * n * m ≤ destination)
    (hpc : initial.pc = 0) (hM : initial.indices 0 = m) (hN : initial.indices 20 = n)
    (hSource : initial.indices 16 = base + 2 * (row * m * n + column * m))
    (hDestination : initial.indices 17 = destination) :
    ∃ ticks final, execute NLAMatrixBlockGather.blockGatherProgram ticks initial = some final ∧
      Halted NLAMatrixBlockGather.blockGatherProgram final ∧ ticks ≤ 27 * (m * m + 1) ∧
      readMatrix final.memory destination m = readBlock initial.memory base n m row column ∧
      (∀ a, a < destination ∨ destination + 2 * m * m ≤ a → final.memory a = initial.memory a) ∧
      (∀ i, 9 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨ticks, final, he, hh, hp, ht, hw, hm, hSourceFrame, hDim, hPtr, hEnd, hi, hr⟩ :=
    NLAMatrixBlockGather.blockGatherProgram_correct m n
      (base + 2 * (row * m * n + column * m)) destination initial hNm hSeparate hpc hM hN hSource hDestination
  refine ⟨ticks, final, he, hh, ht.trans (NLAMatrixBlockGather.blockGather_clock_bound m), ?_, hm, hi, hr⟩
  ext r c
  exact NLAMatrixBlockGather.gathered_complex_entries m n
    (base + 2 * (row * m * n + column * m)) destination initial final hw r.val r.isLt c.val c.isLt

/-- An actual weighted accumulation updates the specified parent block. The
precise outside-rectangle memory frame is retained for the other output blocks. -/
theorem accumulate_block_correct (m n source base row column : ℕ) (initial : MachineState)
    (hNm : m ≤ n)
    (hSeparate : source + 2 * m * m ≤ base + 2 * (row * m * n + column * m) ∨
      base + 2 * (row * m * n + column * m) + 2 * n * m ≤ source)
    (hpc : initial.pc = 0) (hM : initial.indices 0 = m) (hN : initial.indices 20 = n)
    (hSource : initial.indices 16 = source)
    (hDestination : initial.indices 17 = base + 2 * (row * m * n + column * m)) :
    ∃ ticks final, execute NLARealWeightedBlockAxpy.blockAxpyProgram ticks initial = some final ∧
      Halted NLARealWeightedBlockAxpy.blockAxpyProgram final ∧ ticks ≤ 32 * (m * m + 1) ∧
      (∀ r c : Fin m, readBlock final.memory base n m row column r c =
        readBlock initial.memory base n m row column r c +
          (initial.registers 8 : ℂ) * readMatrix initial.memory source m r c) ∧
      (∀ a, (∀ r < m, a < base + 2 * (row * m * n + column * m) + 2 * n * r ∨
        base + 2 * (row * m * n + column * m) + 2 * n * r + 2 * m ≤ a) → final.memory a = initial.memory a) ∧
      (∀ i, 9 ≤ i → final.indices i = initial.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = initial.registers i) := by
  obtain ⟨ticks, final, he, hh, hp, ht, hw, hm, hSourceFrame, hDim, hPtr, hEnd, hi, hr⟩ :=
    NLARealWeightedBlockAxpy.blockAxpyProgram_correct m n source
      (base + 2 * (row * m * n + column * m)) initial hNm hSeparate hpc hM hN hSource hDestination
  refine ⟨ticks, final, he, hh, ht.trans (NLARealWeightedBlockAxpy.blockAxpy_clock_bound m), ?_, hm, hi, hr⟩
  intro r c
  simpa only [readBlock, readMatrix, NLARealWeightedBlockAxpy.complexWord,
    NLAMatrixBlockGather.complexWord] using
    NLARealWeightedBlockAxpy.accumulated_complex_entries m n source
      (base + 2 * (row * m * n + column * m)) initial final hw r.val r.isLt c.val c.isLt

end NLAMatrixMemoryRefinement
