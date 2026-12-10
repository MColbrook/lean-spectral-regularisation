module

public import SpectralRegularisation.Implementation.DiagonalProductInnerWork

@[expose] public section

noncomputable section
namespace NLADiagonalProductRows
open DeterministicSpectralRegularisation NLADiagonalProductProgram NLADiagonalProductInner

def rowReady (s : MachineState) : MachineState := {s with
  pc := 14
  indices := Function.update (Function.update (Function.update s.indices
    2016 (s.indices 2001+2*(s.indices 2014*s.indices 2000)))
      2017 (s.indices 2002+2*s.indices 2014)) 2015 0
  registers := Function.update (Function.update s.registers 8 0) 9 0}

def stored (s : MachineState) : MachineState := {s with
  pc := 36
  indices := Function.update s.indices 2018 (s.indices 2018+2)
  memory := Function.update (Function.update s.memory (s.indices 2018)
    (s.registers 8)) (s.indices 2018+1) (s.registers 9)}

def outputWord (original : ℕ → ℝ) (a b n j : ℕ) : ℝ :=
  if j%2 = 0 then (dotPrefix original a b n (j/2) n).re
  else (dotPrefix original a b n (j/2) n).im

structure OuterInvariant (n a b output : ℕ) (original : ℕ → ℝ)
    (row : ℕ) (s : MachineState) : Prop extends Fixed n a b output row (output+2*row) s where
  memory_eq : s.memory = memoryBlockWrite original output (2*row) (outputWord original a b n)

theorem rowReady_execute (n a b output row pointer : ℕ) (s : MachineState)
    (hp : s.pc = 6) (h : Fixed n a b output row pointer s) :
    execute diagonalProgram 8 s = some (rowReady s) := by
  rcases h with ⟨hn,ha,hb,ho,h1,h2,hs,hr,hp'⟩
  simp [execute,step,diagonalProgram,hp,h1,h2,rowReady,Nat.mul_comm,Nat.mul_left_comm]

theorem rowReady_invariant (n a b output row pointer : ℕ) (s : MachineState)
    (h : Fixed n a b output row pointer s) :
    InnerInvariant n a b output row pointer s.memory 0 (rowReady s) := by
  constructor
  · rcases h with ⟨hn,ha,hb,ho,h1,h2,hs,hr,hp⟩
    constructor <;> simp_all [rowReady]
  · simp [rowReady]
  · simp [rowReady,h.a_eq,h.row_eq,h.n_eq]
  · simp [rowReady,h.b_eq,h.row_eq]
  · rfl
  · apply Complex.ext <;> simp [rowReady,accumulator,dotPrefix_zero]

theorem stored_execute (s : MachineState) (hp : s.pc = 32) (hOne : s.indices 2011 = 1) :
    execute diagonalProgram 4 s = some (stored s) := by
  simp [execute,step,diagonalProgram,hp,hOne,stored,Nat.add_assoc]

theorem stored_fixed (n a b output row pointer : ℕ) (s : MachineState)
    (h : Fixed n a b output row pointer s) :
    Fixed n a b output row (pointer+2) (stored s) := by
  rcases h with ⟨hn,ha,hb,ho,h1,h2,hs,hr,hp⟩
  constructor <;> simp_all [stored]

theorem outputWord_even (original : ℕ → ℝ) (a b n row : ℕ) :
    outputWord original a b n (2*row) = (dotPrefix original a b n row n).re := by
  simp [outputWord]

theorem outputWord_odd (original : ℕ → ℝ) (a b n row : ℕ) :
    outputWord original a b n (2*row+1) = (dotPrefix original a b n row n).im := by
  simp [outputWord,Nat.add_div]

theorem source_word (n source output written offset : ℕ) (original : ℕ → ℝ) (values : ℕ → ℝ)
    (hWritten : written ≤ 2*n) (hOffset : offset < 2*n*n)
    (hSeparate : output+2*n ≤ source ∨ source+2*n*n ≤ output) :
    memoryBlockWrite original output written values (source+offset) = original (source+offset) := by
  apply memoryBlockWrite_outside
  rcases hSeparate with h|h
  · right;omega
  · left;omega

theorem source_complex (n source output written row column : ℕ) (original : ℕ → ℝ)
    (values : ℕ → ℝ) (hWritten : written ≤ 2*n) (hRow : row < n) (hColumn : column < n)
    (hSeparate : output+2*n ≤ source ∨ source+2*n*n ≤ output) :
    NLAComplexScalarProduct.complexWord (memoryBlockWrite original output written values)
      (source+2*(row*n+column)) =
      NLAComplexScalarProduct.complexWord original (source+2*(row*n+column)) := by
  have hBound := NLARectangularTileGeometry.rectangular_index_lt n n row column hRow hColumn
  apply Complex.ext
  · exact source_word n source output written (2*(row*n+column)) original values hWritten
      (by nlinarith only [hBound]) hSeparate
  · change memoryBlockWrite original output written values (source+2*(row*n+column)+1) = _
    simpa [Nat.add_assoc,NLAComplexScalarProduct.complexWord] using source_word n source output written (2*(row*n+column)+1)
      original values hWritten (by nlinarith only [hBound]) hSeparate

theorem dotPrefix_memory_frame (n a b output written row count : ℕ) (original : ℕ → ℝ)
    (values : ℕ → ℝ) (hWritten : written ≤ 2*n) (hRow : row < n) (hCount : count ≤ n)
    (hA : output+2*n ≤ a ∨ a+2*n*n ≤ output)
    (hB : output+2*n ≤ b ∨ b+2*n*n ≤ output) :
    dotPrefix (memoryBlockWrite original output written values) a b n row count =
      dotPrefix original a b n row count := by
  unfold dotPrefix
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j < n := lt_of_lt_of_le (Finset.mem_range.mp hj) hCount
  rw [source_complex n a output written row j original values hWritten hRow hjn hA,
    source_complex n b output written j row original values hWritten hjn hRow hB]

theorem stored_outer_invariant (n a b output row : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (h : OuterInvariant n a b output original row s)
    (hAcc : accumulator s = dotPrefix original a b n row n) :
    OuterInvariant n a b output original (row+1)
      (countedLoopBump (stored s) 2014 2011 5) := by
  have hF := stored_fixed n a b output row (output+2*row) s h.toFixed
  have hRe : s.registers 8 = (dotPrefix original a b n row n).re := congrArg Complex.re hAcc
  have hIm : s.registers 9 = (dotPrefix original a b n row n).im := congrArg Complex.im hAcc
  constructor
  · rcases hF with ⟨hn,ha,hb,ho,h1,h2,hs,hr,hp⟩
    constructor <;> simp_all [countedLoopBump,stored] <;> omega
  · change Function.update (Function.update s.memory (s.indices 2018) (s.registers 8))
      (s.indices 2018+1) (s.registers 9) = _
    rw [h.pointer_eq,h.memory_eq,hRe,hIm]
    rw [show 2*(row+1) = (2*row+1)+1 by omega,memoryBlockWrite_succ,memoryBlockWrite_succ,
      outputWord_even,outputWord_odd]
    rfl

end NLADiagonalProductRows
