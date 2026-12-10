module

public import SpectralRegularisation.Implementation.PolynomialEvenScaleLoopWork

@[expose] public section

noncomputable section
namespace NLAPolynomialEvenScaleProgram
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAPolynomialEvenScaleMachine NLAPolynomialEvenScaleLoop Polynomial

/-- Mathematical interpretation only; the executable routine reads/scales words. -/
def evenScalePolynomial (p : Polynomial ℂ) (scale : ℝ) : Polynomial ℂ :=
  Polynomial.C (scale : ℂ)*Polynomial.contract 2 p

/-- Reuse Mathlib's pinned coefficient contract theorem. -/
theorem evenScalePolynomial_coeff (p : Polynomial ℂ) (scale : ℝ) (i : ℕ) :
    (evenScalePolynomial p scale).coeff i = p.coeff (2*i)*(scale : ℂ) := by
  simp only [evenScalePolynomial,Polynomial.coeff_C_mul,Polynomial.coeff_contract (by decide : (2 : ℕ) ≠ 0)]
  rw [Nat.mul_comm i 2,mul_comm]

theorem evenScalePolynomial_degree_lt (N : ℕ) (p : Polynomial ℂ) (scale : ℝ)
    (hp : p.degree < (2*N : ℕ)) : (evenScalePolynomial p scale).degree < (N : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  rw [evenScalePolynomial_coeff]
  have hZero : p.coeff (2*i) = 0 := Polynomial.coeff_eq_zero_of_degree_lt
    (lt_of_lt_of_le hp (by exact_mod_cast (by omega : 2*N ≤ 2*i)))
  rw [hZero,zero_mul]

theorem evenScaleProgram_polynomial_correct (N source output : ℕ) (p : Polynomial ℂ) (scale : ℝ)
    (hp : p.degree < (2*N : ℕ))
    (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = 0) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) (hScale : s.registers 32 = scale)
    (hWords : ∀ i < N, readComplex s.memory source (2*i) = p.coeff (2*i)) :
    (evenScalePolynomial p scale).degree < (N : WithBot ℕ) ∧
    ∃ steps final, execute evenScaleProgram steps s = some final ∧ Halted evenScaleProgram final ∧
      final.pc = 18 ∧ steps ≤ 12*N+7 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      (∀ i < N, readComplex final.memory output i = (evenScalePolynomial p scale).coeff i) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 8 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 2 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,hRun,hHalt,hPc,hClock,hLimit,hCounter,hWordsOut,hMemory,hIndices,hRegisters⟩ :=
    evenScaleProgram_correct N source output (fun i => p.coeff (2*i)) scale
      hSeparate s hpc hCount hSource hOutput hScale hWords
  refine ⟨evenScalePolynomial_degree_lt N p scale hp,t,final,hRun,hHalt,hPc,hClock,hLimit,hCounter,?_,hMemory,hIndices,hRegisters⟩
  intro i hi
  rw [evenScalePolynomial_coeff]
  exact hWordsOut i hi

theorem evenScaleProgram_polynomial_in_caller (before after : Program) (stop : Instruction)
    (N source output : ℕ) (p : Polynomial ℂ) (scale : ℝ) (hp : p.degree < (2*N : ℕ))
    (hSeparate : source+4*N ≤ output ∨ output+2*N ≤ source) (s : MachineState)
    (hpc : s.pc = before.length) (hCount : s.indices 0 = N)
    (hSource : s.indices 15 = source) (hOutput : s.indices 16 = output) (hScale : s.registers 32 = scale)
    (hWords : ∀ i < N, readComplex s.memory source (2*i) = p.coeff (2*i)) :
    (evenScalePolynomial p scale).degree < (N : WithBot ℕ) ∧
    ∃ steps final, execute (embedProgram before evenScaleProgram after stop) steps s = some final ∧
      (embedProgram before evenScaleProgram after stop)[final.pc]? = some stop ∧
      final.pc = before.length+18 ∧ steps ≤ 12*N+7 ∧ final.indices 0 = N ∧ final.indices 1 = N ∧
      (∀ i < N, readComplex final.memory output i = (evenScalePolynomial p scale).coeff i) ∧
      (∀ x, x < output ∨ output+2*N ≤ x → final.memory x = s.memory x) ∧
      (∀ r, 8 ≤ r → final.indices r = s.indices r) ∧
      (∀ r, 2 ≤ r → final.registers r = s.registers r) := by
  obtain ⟨t,final,hRun,hStop,hPc,hClock,hLimit,hCounter,hWordsOut,hMemory,hIndices,hRegisters⟩ :=
    evenScaleProgram_in_caller before after stop N source output (fun i => p.coeff (2*i)) scale
      hSeparate s hpc hCount hSource hOutput hScale hWords
  refine ⟨evenScalePolynomial_degree_lt N p scale hp,t,final,hRun,hStop,hPc,hClock,hLimit,hCounter,?_,hMemory,hIndices,hRegisters⟩
  intro i hi
  rw [evenScalePolynomial_coeff]
  exact hWordsOut i hi

theorem graeffe_coeff (p : Polynomial ℂ) (i : ℕ) :
    (NLAGraeffeRootSquaring.rootSquare p).coeff i =
      (p*p.comp (-Polynomial.X)).coeff (2*i)*(((-1 : ℝ)^p.natDegree : ℝ) : ℂ) := by
  simp only [NLAGraeffeRootSquaring.rootSquare,Polynomial.coeff_C_mul,
    Polynomial.coeff_contract (by decide : (2 : ℕ) ≠ 0),Nat.mul_comm i 2]
  simp only [Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  exact mul_comm _ _

end NLAPolynomialEvenScaleProgram
end
