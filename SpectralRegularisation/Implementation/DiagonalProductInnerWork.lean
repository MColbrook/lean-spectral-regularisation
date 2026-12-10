module

public import SpectralRegularisation.Implementation.DiagonalProductProgramWork

@[expose] public section

noncomputable section
namespace NLADiagonalProductInner
open DeterministicSpectralRegularisation NLADiagonalProductProgram
open scoped BigOperators

def accumulator (s : MachineState) : ℂ := ⟨s.registers 8,s.registers 9⟩

def dotPrefix (memory : ℕ → ℝ) (a b n row count : ℕ) : ℂ :=
  ∑ j ∈ Finset.range count,
    NLAComplexScalarProduct.complexWord memory (a+2*(row*n+j))*
      NLAComplexScalarProduct.complexWord memory (b+2*(j*n+row))

structure Fixed (n a b output row pointer : ℕ) (s : MachineState) : Prop where
  n_eq : s.indices 2000 = n
  a_eq : s.indices 2001 = a
  b_eq : s.indices 2002 = b
  output_eq : s.indices 2003 = output
  one : s.indices 2011 = 1
  two : s.indices 2013 = 2
  stride : s.indices 2012 = 2*n
  row_eq : s.indices 2014 = row
  pointer_eq : s.indices 2018 = pointer

structure InnerInvariant (n a b output row pointer : ℕ) (original : ℕ → ℝ)
    (j : ℕ) (s : MachineState) : Prop extends Fixed n a b output row pointer s where
  counter_eq : s.indices 2015 = j
  left_pointer : s.indices 2016 = a+2*(row*n+j)
  right_pointer : s.indices 2017 = b+2*(j*n+row)
  memory_eq : s.memory = original
  accumulator_eq : accumulator s = dotPrefix original a b n row j

theorem dotPrefix_zero (memory : ℕ → ℝ) (a b n row : ℕ) : dotPrefix memory a b n row 0 = 0 := by
  simp [dotPrefix]

theorem dotPrefix_succ (memory : ℕ → ℝ) (a b n row j : ℕ) :
    dotPrefix memory a b n row (j+1) = dotPrefix memory a b n row j+
      NLAComplexScalarProduct.complexWord memory (a+2*(row*n+j))*
        NLAComplexScalarProduct.complexWord memory (b+2*(j*n+row)) := by
  simp only [dotPrefix,Finset.sum_range_succ]

theorem term_fixed (n a b output row pointer : ℕ) (s : MachineState)
    (h : Fixed n a b output row pointer s) : Fixed n a b output row pointer (termResult s) := by
  rcases h with ⟨hn,ha,hb,ho,h1,h2,hs,hr,hp⟩
  constructor <;> simp_all [termResult,loaded,fields,accumulated,NLAComplexScalarProduct.fields]

theorem term_invariant (n a b output row pointer j : ℕ) (original : ℕ → ℝ)
    (s : MachineState) (h : InnerInvariant n a b output row pointer original j s) :
    InnerInvariant n a b output row pointer original (j+1)
      (countedLoopBump (termResult s) 2015 2011 14) := by
  have hFixed := term_fixed n a b output row pointer s h.toFixed
  have hAcc : accumulator (termResult s) = dotPrefix original a b n row (j+1) := by
    calc
      _ = accumulator s+NLAComplexScalarProduct.complexWord s.memory (s.indices 2016)*
          NLAComplexScalarProduct.complexWord s.memory (s.indices 2017) := term_accumulator s
      _ = dotPrefix original a b n row j+
          NLAComplexScalarProduct.complexWord original (a+2*(row*n+j))*
            NLAComplexScalarProduct.complexWord original (b+2*(j*n+row)) := by
        rw [h.accumulator_eq,h.left_pointer,h.right_pointer,h.memory_eq]
      _ = _ := (dotPrefix_succ original a b n row j).symm
  constructor
  · rcases hFixed with ⟨hn,ha,hb,ho,h1,h2,hs,hr,hp⟩
    constructor <;> simp_all [countedLoopBump]
  · simp [countedLoopBump,termResult,loaded,fields,accumulated,NLAComplexScalarProduct.fields,h.counter_eq,h.one]
  · simp [countedLoopBump,termResult,loaded,fields,accumulated,NLAComplexScalarProduct.fields,h.left_pointer]
    ring
  · simp [countedLoopBump,termResult,loaded,fields,accumulated,NLAComplexScalarProduct.fields,h.right_pointer,h.stride]
    ring
  · simpa [countedLoopBump] using (term_memory s).trans h.memory_eq
  · exact hAcc

theorem inner_loop (n a b output row pointer : ℕ) (original : ℕ → ℝ) (s : MachineState)
    (hp : s.pc = 14) (h : InnerInvariant n a b output row pointer original 0 s) :
    ∃ ticks final, execute diagonalProgram ticks s = some final ∧ final.pc = 32 ∧
      InnerInvariant n a b output row pointer original n {final with pc := 14} ∧ ticks ≤ 18*n+1 := by
  have hBody (j : ℕ) (state : MachineState) (hj : j < n) (hpc : state.pc = 14)
      (hCounter : state.indices 2015 = j) (hLimit : state.indices 2000 = n)
      (hOne : state.indices 2011 = 1)
      (hInv : InnerInvariant n a b output row pointer original j state) :
      ∃ t result, execute diagonalProgram t {state with pc := 15} = some result ∧ t ≤ 16 ∧
        result.pc = 31 ∧ result.indices 2015 = j ∧ result.indices 2000 = n ∧ result.indices 2011 = 1 ∧
        InnerInvariant n a b output row pointer original (j+1)
          (countedLoopBump result 2015 2011 14) := by
    refine ⟨16,termResult state,term_execute {state with pc := 15} rfl hOne,by decide,rfl,?_,?_,?_,
      term_invariant n a b output row pointer j original state hInv⟩
    · simpa [termResult,loaded,fields,accumulated,NLAComplexScalarProduct.fields] using hCounter
    · exact (term_fixed n a b output row pointer state hInv.toFixed).n_eq
    · exact (term_fixed n a b output row pointer state hInv.toFixed).one
  obtain ⟨t,final,he,hpc,hCounter,hLimit,hOne,hInv,ht⟩ :=
    countedLoop_execution diagonalProgram 2015 2000 2011 14 15 31 32 n 16
      (by decide) (by decide) (by rfl) (by rfl)
      (InnerInvariant n a b output row pointer original) hBody n 0 s (by omega)
      hp h.counter_eq h.n_eq h.one h
  exact ⟨t,final,he,hpc,hInv,by omega⟩

end NLADiagonalProductInner
