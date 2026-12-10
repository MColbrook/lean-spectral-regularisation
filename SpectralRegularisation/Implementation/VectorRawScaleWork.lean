module

public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency
public import SpectralRegularisation.Implementation.VectorSquaredSumMeaningWork

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace NLAVectorRawScale
open DeterministicSpectralRegularisation Polynomial NLAPolynomialDegree
open NLAComplexPolynomialScale

/-- Finite packaging of an arbitrary raw table, constructed inside the proof. -/
def wordPolynomial (count base : ℕ) (memory : ℕ → ℝ) : Polynomial ℂ :=
  ∑ i : Fin count, C (readComplex memory base i) * X ^ (i : ℕ)

theorem wordPolynomial_degree (count base : ℕ) (memory : ℕ → ℝ) :
    (wordPolynomial count base memory).degree < (count : WithBot ℕ) := by
  exact degree_sum_fin_lt _

theorem wordPolynomial_coeff (count base : ℕ) (memory : ℕ → ℝ)
    (i : ℕ) (hi : i < count) :
    (wordPolynomial count base memory).coeff i = readComplex memory base i := by
  classical
  simp only [wordPolynomial, finsetSum_coeff, coeff_C_mul_X_pow]
  have heq (j : Fin count) : (i = (j : ℕ)) ↔ j = ⟨i, hi⟩ := by
    simp only [Fin.ext_iff]
    omega
  simp_rw [heq]
  simp

structure Result (count base : ℕ) (scalar : ℂ)
    (initial final : MachineState) : Prop where
  words : ∀ i < count, readComplex final.memory base i =
    readComplex initial.memory base i / scalar
  memory : ∀ addr, addr < base ∨ base + 2 * count ≤ addr →
    final.memory addr = initial.memory addr
  indices : ∀ i, 7 ≤ i → final.indices i = initial.indices i
  registers : ∀ i, 8 ≤ i → final.registers i = initial.registers i
  index0 : final.indices 0 = initial.indices 0
  index1 : final.indices 1 = initial.indices 1

/-- Reuse the checked in-place kernel, without requiring a supplied polynomial. -/
theorem scaleProgram_correct (count base : ℕ) (scalar : ℂ) (initial : MachineState)
    (hpc : initial.pc = 0) (hBase : initial.indices 15 = base)
    (hCount : initial.indices 16 = count) (hScalar : leadingValue initial = scalar)
    (hNonzero : count = 0 ∨ scalar ≠ 0) :
    ∃ final, execute NLAComplexPolynomialScale.scaleProgram (18 * count + 7) initial =
      some final ∧ Halted NLAComplexPolynomialScale.scaleProgram final ∧
      final.pc = 24 ∧ Result count base scalar initial final := by
  obtain ⟨final, hex, hhalt, hpcf, h16, h5, h6, hs, hw, hd, hrec, hm, hn, hr, h0, h1⟩ :=
    NLAComplexPolynomialScale.scaleProgram_correct count base
      (wordPolynomial count base initial.memory) scalar initial hpc hBase hCount
      hScalar hNonzero (wordPolynomial_degree ..) (by
        intro i hi
        exact (wordPolynomial_coeff count base initial.memory i hi).symm)
  refine ⟨final, hex, hhalt, hpcf, ?_⟩
  refine ⟨?_, hm, hn, hr, h0, h1⟩
  intro i hi
  rw [hw i hi, scaledPolynomial_coeff, wordPolynomial_coeff count base initial.memory i hi]

theorem scaleProgram_in_caller (before after : Program) (stop : Instruction)
    (count base : ℕ) (scalar : ℂ) (initial : MachineState)
    (hpc : initial.pc = before.length) (hBase : initial.indices 15 = base)
    (hCount : initial.indices 16 = count) (hScalar : leadingValue initial = scalar)
    (hNonzero : count = 0 ∨ scalar ≠ 0) :
    ∃ final, execute (embedProgram before NLAComplexPolynomialScale.scaleProgram after stop)
      (18 * count + 7) initial = some final ∧
      (embedProgram before NLAComplexPolynomialScale.scaleProgram after stop)[final.pc]? =
        some stop ∧ final.pc = before.length + 24 ∧
      Result count base scalar initial final := by
  obtain ⟨final, hex, hstop, hpcf, h16, h5, h6, hs, hw, hd, hrec, hm, hn, hr, h0, h1⟩ :=
    NLAComplexPolynomialScale.scaleProgram_in_caller before after stop count base
      (wordPolynomial count base initial.memory) scalar initial hpc hBase hCount
      hScalar hNonzero (wordPolynomial_degree ..) (by
        intro i hi
        exact (wordPolynomial_coeff count base initial.memory i hi).symm)
  refine ⟨final, hex, hstop, hpcf, ?_⟩
  refine ⟨?_, hm, hn, hr, h0, h1⟩
  intro i hi
  rw [hw i hi, scaledPolynomial_coeff, wordPolynomial_coeff count base initial.memory i hi]

theorem real_components (count base : ℕ) (scalar : ℝ)
    (initial final : MachineState) (h : Result count base (scalar : ℂ) initial final) :
    ∀ i < count,
      final.memory (base + 2 * i) = initial.memory (base + 2 * i) / scalar ∧
      final.memory (base + 2 * i + 1) = initial.memory (base + 2 * i + 1) / scalar := by
  intro i hi
  have hw := h.words i hi
  have hre := congrArg Complex.re hw
  have him := congrArg Complex.im hw
  have hdiv (v : ℝ) : v * scalar / (scalar * scalar) = v / scalar := by
    by_cases hz : scalar = 0
    · simp [hz]
    · field_simp
  simpa [readComplex, Complex.div_re, Complex.div_im, Complex.normSq_apply,
    pow_two, hdiv] using And.intro hre him

end NLAVectorRawScale
end
