module

public import SpectralRegularisation.Implementation.MatrixRecursiveExecutionWork

@[expose] public section

noncomputable section
namespace NLAMatrixPaddingMemory

open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLAUniformMatrixSchedulerTerms NLAMatrixMemoryRefinement NLAMatrixOutputForms
open NLAFixedRankMatrixRecursion

/-! Exact link between ordinary zero-filled strided copies and the padded
matrix algebra used by the arbitrary-size wrapper. -/

theorem paddingEquiv_inl_value (n N : ℕ) (h : n ≤ N) (i : Fin n) :
    (paddingEquiv n N h (Sum.inl i)).val = i.val := by
  simp [paddingEquiv]

theorem paddingEquiv_inr_value (n N : ℕ) (h : n ≤ N) (i : Fin (N-n)) :
    (paddingEquiv n N h (Sum.inr i)).val = n+i.val := by
  simp [paddingEquiv]

theorem padded_matrix_eq_zeroPad (n N : ℕ) (h : n ≤ N)
    (A : Matrix (Fin n) (Fin n) ℂ) (P : Matrix (Fin N) (Fin N) ℂ)
    (hInside : ∀ i j : Fin n, P (paddingEquiv n N h (Sum.inl i)) (paddingEquiv n N h (Sum.inl j)) = A i j)
    (hOutside : ∀ i j : Fin N, n ≤ i.val ∨ n ≤ j.val → P i j = 0) :
    P = zeroPad n N h A := by
  ext i j
  obtain ⟨i,rfl⟩ := (paddingEquiv n N h).surjective i
  obtain ⟨j,rfl⟩ := (paddingEquiv n N h).surjective j
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simpa [zeroPad,Matrix.submatrix] using hInside i j
    | inr j =>
      have hZero := hOutside (paddingEquiv n N h (Sum.inl i)) (paddingEquiv n N h (Sum.inr j))
        (Or.inr (by rw [paddingEquiv_inr_value]; omega))
      simpa [zeroPad,Matrix.submatrix] using hZero
  | inr i =>
    have hi : n ≤ (paddingEquiv n N h (Sum.inr i)).val := by rw [paddingEquiv_inr_value]; omega
    cases j with
    | inl j =>
      simpa [zeroPad,Matrix.submatrix] using
        hOutside (paddingEquiv n N h (Sum.inr i)) (paddingEquiv n N h (Sum.inl j)) (Or.inl hi)
    | inr j =>
      simpa [zeroPad,Matrix.submatrix] using
        hOutside (paddingEquiv n N h (Sum.inr i)) (paddingEquiv n N h (Sum.inr j)) (Or.inl hi)

/-- An out-of-block global matrix entry lies outside every actually written
row segment, including both words of its ordinary complex encoding. -/
theorem padded_word_outside (n N base : ℕ) (hN : n ≤ N) (i j : Fin N)
    (bit : ℕ) (hBit : bit < 2) (hOutside : n ≤ i.val ∨ n ≤ j.val) :
    ∀ r < n, base+2*(N*i.val+j.val)+bit < base+2*N*r ∨
      base+2*N*r+2*n ≤ base+2*(N*i.val+j.val)+bit := by
  intro r hr
  by_contra hNot
  push_neg at hNot
  have hLower : base+2*(r*N+0) ≤ base+2*(i.val*N+j.val)+bit := by
    nlinarith only [hNot.1]
  have hUpper : base+2*(i.val*N+j.val)+bit < base+2*(r*N+0)+2*n := by
    nlinarith only [hNot.2]
  have hRows := word_segment_row_unique base N i.val j.val r 0 n bit
    j.isLt (by omega) hBit hLower hUpper
  rcases hOutside with hi | hj
  · omega
  · rw [hRows] at hUpper
    nlinarith only [hUpper,hj,Nat.zero_le bit]

theorem zero_block_of_zero_matrix (n N base : ℕ) (hN : n ≤ N) (memory : ℕ → ℝ)
    (hZero : readMatrix memory base N = 0) :
    readBlock memory base N n 0 0 = 0 := by
  ext i j
  have hi : i.val < N := lt_of_lt_of_le i.isLt hN
  have hj : j.val < N := lt_of_lt_of_le j.isLt hN
  have h := congrArg (fun M => M ⟨i.val,hi⟩ ⟨j.val,hj⟩) hZero
  simpa [readBlock,readMatrix] using h

theorem zeroPad_of_strided_copy (n N source destination : ℕ) (hN : n ≤ N)
    (before after : ℕ → ℝ)
    (hZero : readMatrix before destination N = 0)
    (hBlock : readBlock after destination N n 0 0 = readMatrix before source n)
    (hFrame : ∀ a, (∀ r < n, a < destination+2*N*r ∨ destination+2*N*r+2*n ≤ a) →
      after a = before a) :
    readMatrix after destination N = zeroPad n N hN (readMatrix before source n) := by
  apply padded_matrix_eq_zeroPad n N hN
  · intro i j
    have h := congrArg (fun M => M i j) hBlock
    simpa [readBlock,readMatrix,NLAMatrixBlockGather.complexWord,paddingEquiv_inl_value] using h
  · intro i j hOutside
    have hEven := hFrame _ (padded_word_outside n N destination hN i j 0 (by decide) hOutside)
    have hOdd := hFrame _ (padded_word_outside n N destination hN i j 1 (by decide) hOutside)
    simp only [Nat.add_zero] at hEven
    have hInitial := congrArg (fun M => M i j) hZero
    change Complex.mk (after _) (after _) = 0
    rw [hEven,hOdd]
    exact hInitial


/-- Actual ordinary-word real-AXPY execution produces the mathematical zero
extension. The cleared destination is an input contract discharged by the
root's preceding actual zero loop; no coefficient/value oracle is supplied. -/
theorem copy_zeroPad_execute (n N source destination : ℕ) (hN : n ≤ N)
    (s : MachineState) (hpc : s.pc = 0)
    (hCount : s.indices 0 = n) (hStride : s.indices 20 = N)
    (hSource : s.indices 16 = source) (hDestination : s.indices 17 = destination)
    (hOne : s.registers 8 = 1) (hSeparate : source+2*n*n ≤ destination)
    (hZero : readMatrix s.memory destination N = 0) :
    ∃ ticks final, execute NLARealWeightedBlockAxpy.blockAxpyProgram ticks s = some final ∧
      Halted NLARealWeightedBlockAxpy.blockAxpyProgram final ∧ final.pc = 22 ∧
      ticks ≤ 18*n*n+5*n+10 ∧
      readMatrix final.memory destination N = zeroPad n N hN (readMatrix s.memory source n) ∧
      (∀ a, (∀ r < n, a < destination+2*N*r ∨ destination+2*N*r+2*n ≤ a) → final.memory a = s.memory a) ∧
      (∀ a, source ≤ a → a < source+2*n*n → final.memory a = s.memory a) ∧
      (∀ i, 9 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨ticks,final,hExecution,hHalt,hPC,hTicks,hWords,hMemory,hSourceMemory,
      hFinalCount,hSourceEnd,hDestinationEnd,hIndices,hRegisters⟩ :=
    NLARealWeightedBlockAxpy.blockAxpyProgram_correct n N source destination s hN
      (Or.inl hSeparate) hpc hCount hStride hSource hDestination
  have hInitialBlock := zero_block_of_zero_matrix n N destination hN s.memory hZero
  have hBlock : readBlock final.memory destination N n 0 0 = readMatrix s.memory source n := by
    ext i j
    have hUpdate : readBlock final.memory destination N n 0 0 i j =
        readBlock s.memory destination N n 0 0 i j +
          (s.registers 8 : ℂ)*readMatrix s.memory source n i j := by
      simpa [readBlock,readMatrix,NLARealWeightedBlockAxpy.complexWord,
        NLAMatrixBlockGather.complexWord] using
        NLARealWeightedBlockAxpy.accumulated_complex_entries n N source destination s final hWords
          i.val i.isLt j.val j.isLt
    have hInitial := congrArg (fun M => M i j) hInitialBlock
    change readBlock s.memory destination N n 0 0 i j = (0 : ℂ) at hInitial
    simpa only [hInitial,hOne,Complex.ofReal_one,one_mul,zero_add] using hUpdate
  exact ⟨ticks,final,hExecution,hHalt,hPC,hTicks,
    zeroPad_of_strided_copy n N source destination hN s.memory final.memory hZero hBlock hMemory,
    hMemory,hSourceMemory,hIndices,hRegisters⟩


theorem strided_frame_outside (n N destination : ℕ) (hN : n ≤ N)
    (before after : ℕ → ℝ)
    (hFrame : ∀ a, (∀ r < n, a < destination+2*N*r ∨ destination+2*N*r+2*n ≤ a) → after a = before a) :
    ∀ a, a < destination ∨ destination+2*N*n ≤ a → after a = before a := by
  intro a ha
  apply hFrame
  intro r hr
  rcases ha with hLow | hHigh
  · left; omega
  · right
    have hRows := Nat.mul_le_mul_left N hr
    nlinarith only [hRows,hN,hHigh]

theorem readMatrix_low_frame (before after : ℕ → ℝ) (base n stop : ℕ)
    (hEnd : base+2*n*n ≤ stop) (hLow : ∀ a, a < stop → after a = before a) :
    readMatrix after base n = readMatrix before base n := by
  apply readMatrix_congr
  intro j hj
  exact hLow _ (by omega)

theorem cleared_pair_matrices (base N : ℕ) (memory : ℕ → ℝ)
    (hWords : ∀ j < 4*N*N, memory (base+j) = 0) :
    readMatrix memory base N = 0 ∧ readMatrix memory (base+2*N*N) N = 0 := by
  constructor
  · apply readMatrix_zero
    intro j hj
    exact hWords j (by nlinarith only [hj,Nat.zero_le (N*N)])
  · apply readMatrix_zero
    intro j hj
    have h := hWords (2*N*N+j) (by nlinarith only [hj])
    simpa only [Nat.add_assoc] using h

end NLAMatrixPaddingMemory

