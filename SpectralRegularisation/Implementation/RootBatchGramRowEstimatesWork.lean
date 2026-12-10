module

public import SpectralRegularisation.Implementation.RootBatchPairedMomentTablesWork
public import SpectralRegularisation.Implementation.RootBatchEstimatedTaxicabScoreWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open NLAPolynomialDegree NLALocalIterationMixedMomentContraction NLALocalIterationMixedMomentExecutionData
open scoped BigOperators

def gramCoefficients (m C t : ℕ) (mem : ℕ → ℝ) (j : Fin m) : ℂ :=
  readComplex mem C (m*t+j.val)
def gramEntries (m G t : ℕ) (mem : ℕ → ℝ) (j l : Fin m) : ℂ :=
  readComplex mem G ((m*m)*t+m*j.val+l.val)

/-- The retained reference supplies a feature decomposition and an accuracy
bound per Gram entry. Each evaluated row then attains the 5% score contract. -/
theorem gram_row_estimates {m k d : ℕ} (C G t : ℕ) (mem : ℕ → ℝ) (R : Fin k → Fin d → ℂ)
    (F : Fin d → Fin m → ℂ) (scale ε : ℝ) (eps : 0≤ε)
    (source : vectorSquare (synthesizedVector R F (gramCoefficients m C t mem))=scale^2)
    (entries : ∀ j l, ‖gramEntries m G t mem j l-gramMoment R F j l‖≤ε)
    (precision : ε*(∑ j,‖gramCoefficients m C t mem j‖)^2≤scale^2/20) :
    squaredNormEstimate (rowForm m C G t mem).re scale := by
  have est:=gram_moment_error R F (gramEntries m G t mem) (gramCoefficients m C t mem) ε eps entries
  rw [source] at est
  have bound:=abs_le.mp (est.trans precision)
  change - (scale^2/20)≤(rowForm m C G t mem).re-scale^2 ∧
    (rowForm m C G t mem).re-scale^2≤scale^2/20 at bound
  unfold squaredNormEstimate
  constructor <;> linarith only [bound.1,bound.2]

end NLARootBatch
end
