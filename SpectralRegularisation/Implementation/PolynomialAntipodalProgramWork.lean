module

public import SpectralRegularisation.Implementation.PolynomialAntipodalLoopWork

@[expose] public section

noncomputable section
namespace NLAPolynomialAntipodalProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAPolynomialAntipodalMachine
  NLAPolynomialAntipodalLoop Polynomial

/-- Coefficient-level antipodal substitution, using Mathlib's polynomial
    induction/monomial composition and coefficient APIs at the pinned revision. -/
theorem coeff_comp_neg_X (p : Polynomial ℂ) (i : ℕ) :
    (p.comp (-Polynomial.X)).coeff i = p.coeff i*((-1 : ℂ)^i) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp,Polynomial.coeff_add,hp,hq]
    ring
  | monomial n a =>
    have hNeg : (-Polynomial.X : Polynomial ℂ) = Polynomial.C (-1)*Polynomial.X := by simp
    have hNegPow : (-Polynomial.X : Polynomial ℂ)^n = Polynomial.C ((-1 : ℂ)^n)*Polynomial.X^n := by
      rw [hNeg,mul_pow,map_pow]
    rw [Polynomial.monomial_comp,hNegPow]
    simp only [Polynomial.coeff_C_mul,Polynomial.coeff_X_pow,Polynomial.coeff_monomial]
    by_cases h : n = i
    · subst i
      simp
    · have hi : i ≠ n := by omega
      simp [h,hi]

theorem antipodal_degree_lt (N : ℕ) (p : Polynomial ℂ) (hp : p.degree < (N : WithBot ℕ)) :
    (p.comp (-Polynomial.X)).degree < (N : WithBot ℕ) := by
  simpa only [Polynomial.degree_comp_neg_X] using hp

theorem antipodalProgram_polynomial_correct (N source output : ℕ) (p : Polynomial ℂ)
    (hp : p.degree < (N : WithBot ℕ))
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = p.coeff i) :
    (p.comp (-Polynomial.X)).degree < (N : WithBot ℕ) ∧
    ∃ steps final, execute antipodalProgram steps s = some final ∧ Halted antipodalProgram final ∧
      final.pc = 20 ∧ steps ≤ 13*N+8 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      final.registers 0 = (-1 : ℝ)^N ∧ final.registers 1 = -1 ∧
      (∀ i < N, readComplex final.memory output i = (p.comp (-Polynomial.X)).coeff i) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,hRun,hHalt,hPc,hClock,hLimit,hCounter,hSign,hNeg,hWordsOut,hMemory,hIndices,hRegisters⟩ :=
    antipodalProgram_correct N source output p.coeff hSeparate s hpc hCount hSource hOutput hWords
  refine ⟨antipodal_degree_lt N p hp,t,final,hRun,hHalt,hPc,hClock,hLimit,hCounter,hSign,hNeg,?_,hMemory,hIndices,hRegisters⟩
  intro i hi
  rw [coeff_comp_neg_X]
  exact hWordsOut i hi

theorem antipodalProgram_polynomial_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (p : Polynomial ℂ) (hp : p.degree < (N : WithBot ℕ))
    (hSeparate : source+2*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output)
    (hWords : ∀ i < N, readComplex s.memory source i = p.coeff i) :
    (p.comp (-Polynomial.X)).degree < (N : WithBot ℕ) ∧
    ∃ steps final, execute (embedProgram before antipodalProgram after stop) steps s = some final ∧
      (embedProgram before antipodalProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+20 ∧ steps ≤ 13*N+8 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      final.registers 0 = (-1 : ℝ)^N ∧ final.registers 1 = -1 ∧
      (∀ i < N, readComplex final.memory output i = (p.comp (-Polynomial.X)).coeff i) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 6 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 4 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,hRun,hStop,hPc,hClock,hLimit,hCounter,hSign,hNeg,hWordsOut,hMemory,hIndices,hRegisters⟩ :=
    antipodalProgram_in_caller before after stop N source output p.coeff hSeparate s hpc hCount hSource hOutput hWords
  refine ⟨antipodal_degree_lt N p hp,t,final,hRun,hStop,hPc,hClock,hLimit,hCounter,hSign,hNeg,?_,hMemory,hIndices,hRegisters⟩
  intro i hi
  rw [coeff_comp_neg_X]
  exact hWordsOut i hi

/-- The one multiplication used by the later caller's normalizing instruction
    has the exact Graeffe sign when the count is the true degree plus1. -/
theorem normalization_sign (m : ℕ) (s : MachineState)
    (hSign : s.registers 0 = (-1 : ℝ)^(m+1)) (hNeg : s.registers 1 = -1) :
    s.registers 0*s.registers 1 = (-1 : ℝ)^m := by
  rw [hSign,hNeg,pow_succ]
  ring

end NLAPolynomialAntipodalProgram
end
