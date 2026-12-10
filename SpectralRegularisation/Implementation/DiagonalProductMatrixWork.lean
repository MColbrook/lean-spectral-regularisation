module

public import SpectralRegularisation.Implementation.DiagonalProductRootWork
public import SpectralRegularisation.Implementation.RectangularCropRootWork

@[expose] public section

noncomputable section
namespace NLADiagonalProductMatrix
open Matrix DeterministicSpectralRegularisation NLARectangularCropRoot
  NLADiagonalProductProgram NLADiagonalProductInner NLADiagonalProductRoot

theorem dotPrefix_matrix (n a b : ℕ) (original : ℕ → ℝ) (i : Fin n) :
    dotPrefix original a b n i.val n = (readRect original a n n*readRect original b n n) i i := by
  rw [Matrix.mul_apply]
  simpa only [dotPrefix,readRect,NLAComplexScalarProduct.complexWord,Nat.mul_comm] using
    (Fin.sum_univ_eq_sum_range (fun j =>
      NLAComplexScalarProduct.complexWord original (a+2*(i.val*n+j))*
        NLAComplexScalarProduct.complexWord original (b+2*(j*n+i.val))) n).symm

theorem diagonalProgram_matrix_correct (n a b output : ℕ) (s : MachineState)
    (hp : s.pc = 0) (hN : s.indices 2000 = n) (hA0 : s.indices 2001 = a)
    (hB0 : s.indices 2002 = b) (hOutput : s.indices 2003 = output)
    (hA : output+2*n ≤ a ∨ a+2*n*n ≤ output)
    (hB : output+2*n ≤ b ∨ b+2*n*n ≤ output) :
    ∃ ticks final, execute diagonalProgram ticks s = some final ∧ Halted diagonalProgram final ∧
      final.pc = 37 ∧ ticks ≤ 18*n*n+15*n+6 ∧
      (∀ i : Fin n, NLAComplexScalarProduct.complexWord final.memory (output+2*i.val) =
        (readRect s.memory a n n*readRect s.memory b n n) i i) ∧
      (∀ x, x < output ∨ output+2*n ≤ x → final.memory x = s.memory x) ∧
      final.indices 2000 = n ∧ final.indices 2001 = a ∧ final.indices 2002 = b ∧
      final.indices 2003 = output ∧ (∀ i, 2020 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 10 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hpc,ht,hValue,hm,hN',hA',hB',ho',hi,hr⟩ :=
    diagonalProgram_correct n a b output s hp hN hA0 hB0 hOutput hA hB
  refine ⟨t,final,he,hh,hpc,ht,?_,hm,hN',hA',hB',ho',hi,hr⟩
  intro i
  rw [hValue i.val i.isLt,dotPrefix_matrix]

/-- The exact clock is uniformly quadratic, including dimension zero. -/
theorem diagonalClock_quadratic (n : ℕ) : 18*n*n+15*n+6 ≤ 40*(n*n+1) := by
  nlinarith [sq_nonneg (n-1 : ℤ)]

end NLADiagonalProductMatrix
