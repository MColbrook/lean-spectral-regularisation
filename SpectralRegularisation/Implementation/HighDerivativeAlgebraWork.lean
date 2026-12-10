module

/- High derivatives from the already executed factorial-scaled reverse table.
   Reuses Mathlib Polynomial.coeff_iterate_derivative and
   Nat.factorial_mul_descFactorial (Apache2), and the attributed Taylor code.
   The derivative order is an ordinary natural argument, not repeated runtime
   differentiation. This file supplies algebra and an actual extraction call;
   the enclosing scaling/allocation/normalization program is separate. -/
public import SpectralRegularisation.Implementation.TaylorConvolutionAlgebraWork
public import SpectralRegularisation.Implementation.TaylorDescaleLoopWork
public import Mathlib.Algebra.Polynomial.Derivative

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAHighDerivativeAlgebra
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLATaylorFactorialAlgebra NLATaylorConvolutionAlgebra

theorem factorial_ratio_desc (j l : ℕ) :
    factorialScalar (j+l)=factorialScalar j*((j+l).descFactorial l:ℂ) := by
  have h := Nat.factorial_mul_descFactorial (show l ≤ j+l by omega)
  rw [show j+l-l=j by omega] at h
  unfold factorialScalar
  exact_mod_cast h.symm

theorem iterate_derivative_coeff_factorial (p : ℂ[X]) (l j : ℕ) :
    (derivative^[l] p).coeff j=p.coeff (j+l)*factorialScalar (j+l)/factorialScalar j := by
  rw [coeff_iterate_derivative,nsmul_eq_mul,factorial_ratio_desc]
  field_simp [factorialScalar_ne_zero j]
  <;> ring

theorem derivative_natDegree_le (p : ℂ[X]) (m l : ℕ) (hDegree : p.natDegree ≤ m) :
    (derivative^[l] p).natDegree ≤ m-l :=
  (natDegree_iterate_derivative p l).trans (Nat.sub_le_sub_right hDegree l)

theorem derivative_top_coeff (p : ℂ[X]) (m l : ℕ) (hl : l ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) :
    (derivative^[l] p).coeff (m-l)=factorialScalar m/factorialScalar (m-l) := by
  have hCoeff : p.coeff m=1 := by rw [←hDegree];exact hMonic.coeff_natDegree
  rw [iterate_derivative_coeff_factorial,show m-l+l=m by omega,hCoeff,one_mul]

theorem derivative_ne_zero (p : ℂ[X]) (m l : ℕ) (hl : l ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) : derivative^[l] p ≠ 0 := by
  have hTop : (derivative^[l] p).coeff (m-l) ≠ 0 := by
    rw [derivative_top_coeff p m l hl hMonic hDegree]
    exact div_ne_zero (factorialScalar_ne_zero m) (factorialScalar_ne_zero (m-l))
  intro hZero
  apply hTop
  rw [hZero,coeff_zero]

theorem weightedReverse_descale (p : ℂ[X]) (m l j : ℕ) (hl : l ≤ m) (hj : j ≤ m-l) :
    (weightedReverse m p).coeff (m-l-j)/factorialScalar j=(derivative^[l] p).coeff j := by
  rw [weightedReverse_coeff m (m-l-j) p (by omega),show m-(m-l-j)=j+l by omega]
  exact (iterate_derivative_coeff_factorial p l j).symm

theorem descaleProgram_derivative_correct (m l source output : ℕ) (hl : l ≤ m) (p : ℂ[X])
    (hSeparate : source+2*(m-l+1) ≤ output ∨ output+2*(m-l+1) ≤ source)
    (initial : MachineState) (hpc : initial.pc=0) (hCount : initial.indices 0=m-l+1)
    (hSource : initial.indices 15=source) (hOutput : initial.indices 16=output)
    (hWords : ∀ i < m-l+1, readComplex initial.memory source i=(weightedReverse m p).coeff i) :
    ∃ ticks final, execute NLATaylorDescaleMachine.descaleProgram ticks initial=some final ∧
      Halted NLATaylorDescaleMachine.descaleProgram final ∧ final.pc=25 ∧
      ticks ≤ 16*(m-l+1)+10 ∧ final.indices 0=m-l+1 ∧
      (∀ i < m-l+1, readComplex final.memory output i=(derivative^[l] p).coeff i) ∧
      (∀ x, x < output ∨ output+2*(m-l+1) ≤ x → final.memory x=initial.memory x) ∧
      (∀ r, 9 ≤ r → final.indices r=initial.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r=initial.registers r) := by
  obtain ⟨ticks,final,hRun,hHalt,hPc,hClock,hN,hCoeffs,hMemory,hIndices,hRegisters⟩ :=
    NLATaylorDescaleLoop.descaleProgram_correct (m-l+1) source output (weightedReverse m p).coeff
      hSeparate initial hpc hCount hSource hOutput hWords
  refine ⟨ticks,final,hRun,hHalt,hPc,hClock,hN,?_,hMemory,hIndices,hRegisters⟩
  intro i hi
  have h := hCoeffs i hi
  rw [show m-l+1-1-i=m-l-i by omega] at h
  exact h.trans (weightedReverse_descale p m l i hl (by omega))

end NLAHighDerivativeAlgebra
end
