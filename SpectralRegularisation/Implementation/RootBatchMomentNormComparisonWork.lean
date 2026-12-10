module

public import SpectralRegularisation.Implementation.RootBatchGramTailEstimatesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLAResolventVectorAccuracy

/-- The Gram construction estimates a coordinate norm. A separate relative
norm comparison to the original physical vector is sufficient: no equality
of those two vectors, or norm oracle, is substituted for that comparison. -/
theorem squared_estimate_of_norm_comparison (P V E : ℝ)
    (P0 : 0≤P) (V0 : 0≤V)
    (comparison : |V-P|≤P/100)
    (moment : |E-V^2|≤P^2/1000) : squaredNormEstimate E P := by
  obtain ⟨lower,upper⟩ := abs_le.mp comparison
  obtain ⟨errorLower,errorUpper⟩ := abs_le.mp moment
  have low : 0≤V-(99/100:ℝ)*P := by linarith
  have lowPlus : 0≤V+(99/100:ℝ)*P := by positivity
  have high : 0≤(101/100:ℝ)*P-V := by linarith
  have highPlus : 0≤(101/100:ℝ)*P+V := by positivity
  have lowerSquare := mul_nonneg low lowPlus
  have upperSquare := mul_nonneg high highPlus
  unfold squaredNormEstimate
  constructor <;> nlinarith [sq_nonneg P]

end NLARootBatch.MomentConstruction
end
