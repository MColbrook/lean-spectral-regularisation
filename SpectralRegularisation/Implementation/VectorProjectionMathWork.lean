module

public import SpectralRegularisation.Implementation.VectorSquaredSumDataWork
public import SpectralRegularisation.Implementation.ComplexPolynomialScaleWork203502Dependency

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAVectorProjectionMath
open DeterministicSpectralRegularisation NLAPolynomialDegree
open NLAVectorSquaredSumProgram NLAVectorSquaredSumData
open scoped BigOperators

/-- The second vector is the immutable original reference, not the evolving residual. -/
def dot (count u reference : ℕ) (memory : ℕ → ℝ) : ℂ :=
  ∑ j ∈ Finset.range count, star (readComplex memory u j) * readComplex memory reference j

def coefficient (count u reference : ℕ) (memory : ℕ → ℝ) : ℂ :=
  dot count u reference memory / (value count 1 u memory : ℂ)

def outputWord (u residual : ℕ) (memory : ℕ → ℝ) (alpha : ℂ) (i : ℕ) : ℝ :=
  let z := readComplex memory residual (i/2) - alpha * readComplex memory u (i/2)
  if i%2=0 then z.re else z.im

theorem dot_zero (u reference : ℕ) (memory : ℕ → ℝ) : dot 0 u reference memory = 0 := by
  simp [dot]

theorem dot_succ (j u reference : ℕ) (memory : ℕ → ℝ) :
    dot (j+1) u reference memory = dot j u reference memory +
      star (readComplex memory u j) * readComplex memory reference j := by
  simp [dot,Finset.sum_range_succ]

theorem dot_components (j u reference : ℕ) (memory : ℕ → ℝ) :
    (dot (j+1) u reference memory).re = (dot j u reference memory).re +
      (memory (u+2*j)*memory (reference+2*j) +
        memory (u+2*j+1)*memory (reference+2*j+1)) ∧
    (dot (j+1) u reference memory).im = (dot j u reference memory).im +
      (memory (u+2*j)*memory (reference+2*j+1) -
        memory (u+2*j+1)*memory (reference+2*j)) := by
  simp [dot_succ,readComplex,Complex.mul_re,Complex.mul_im] <;> ring

theorem divide_real_components (z : ℂ) (r : ℝ) :
    (z/(r:ℂ)).re = z.re/r ∧ (z/(r:ℂ)).im = z.im/r := by
  have hdiv (v : ℝ) : v*r/(r*r)=v/r := by
    by_cases hr : r=0
    · simp [hr]
    · field_simp
  simp [Complex.div_re,Complex.div_im,Complex.normSq_apply,pow_two,hdiv]

theorem outputWord_even (u residual : ℕ) (memory : ℕ → ℝ) (alpha : ℂ) (j : ℕ) :
    outputWord u residual memory alpha (2*j) =
      (readComplex memory residual j - alpha * readComplex memory u j).re := by
  simp [outputWord]

theorem outputWord_odd (u residual : ℕ) (memory : ℕ → ℝ) (alpha : ℂ) (j : ℕ) :
    outputWord u residual memory alpha (2*j+1) =
      (readComplex memory residual j - alpha * readComplex memory u j).im := by
  have hdiv : (2*j+1)/2=j := by omega
  have hmod : (2*j+1)%2≠0 := by omega
  simp [outputWord,hdiv,hmod]

theorem output_components (u residual : ℕ) (memory : ℕ → ℝ) (alpha : ℂ) (j : ℕ) :
    outputWord u residual memory alpha (2*j) =
      memory (residual+2*j) -
        (alpha.re*memory (u+2*j)-alpha.im*memory (u+2*j+1)) ∧
    outputWord u residual memory alpha (2*j+1) =
      memory (residual+2*j+1) -
        (alpha.re*memory (u+2*j+1)+alpha.im*memory (u+2*j)) := by
  simp [outputWord_even,outputWord_odd,readComplex,Complex.mul_re,Complex.mul_im]

end NLAVectorProjectionMath
end
