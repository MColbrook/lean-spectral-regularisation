module

public import SpectralRegularisation.Implementation.RootBatchGramRowEstimatesWork
public import SpectralRegularisation.Implementation.RootBatchTailNormErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open NLAPolynomialDegree NLALocalIterationMixedMomentContraction NLALocalIterationMixedMomentExecutionData
open scoped BigOperators

theorem vector_square_eq_norm {d : ℕ} (v : Fin d → ℂ) :
    vectorSquare v=‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Fin d))‖^2 := by
  simp only [vectorSquare,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,Complex.normSq_eq_norm_sq]

/-- Entrywise moment error and vector-tail truncation imply the score's 5%
norm contract, including the zero-vector case. -/
theorem gram_row_estimates_with_tail {m k d : ℕ} (C G t : ℕ) (mem : ℕ → ℝ)
    (R : Fin k → Fin d → ℂ) (F : Fin d → Fin m → ℂ)
    (target : Fin k → ℂ) (ε : ℝ) (eps : 0≤ε)
    (entries : ∀ j l, ‖gramEntries m G t mem j l-gramMoment R F j l‖≤ε)
    (precision : ε*(∑ j,‖gramCoefficients m C t mem j‖)^2≤
      ‖(WithLp.toLp 2 target : EuclideanSpace ℂ (Fin k))‖^2/1000)
    (tail : ‖(WithLp.toLp 2 target : EuclideanSpace ℂ (Fin k))-
      WithLp.toLp 2 (synthesizedVector R F (gramCoefficients m C t mem))‖≤
      ‖(WithLp.toLp 2 target : EuclideanSpace ℂ (Fin k))‖/1000) :
    squaredNormEstimate (rowForm m C G t mem).re
      ‖(WithLp.toLp 2 target : EuclideanSpace ℂ (Fin k))‖ := by
  have estimate:=gram_moment_error R F (gramEntries m G t mem) (gramCoefficients m C t mem) ε eps entries
  rw [vector_square_eq_norm] at estimate
  apply square_estimate_of_vector_error _ _ _ tail
  exact estimate.trans precision

end NLARootBatch
end
