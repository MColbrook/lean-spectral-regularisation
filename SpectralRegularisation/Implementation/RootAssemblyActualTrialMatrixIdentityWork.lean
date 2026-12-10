module

public import SpectralRegularisation.Implementation.RootAssemblyExecutedGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootIndividualReference
/-- The two rectangular factors give the actual accepted matrix, including its original
rank-one starter, when added to the stored reference matrix. -/
theorem actual_trial_matrix {n r l : ℕ} (D : SourceData n r l) (B₀ : CMatrix n)
    (old : B₀ = D.X₀ * diagonal D.eigenvals * D.W₀) :
    B₀ + (D.X₀ * (D.Q * D.F)) * (D.Sᴴ * D.W₀) = D.B := by
  rw [old, D.matrix, Matrix.mul_add, Matrix.add_mul]
  simp only [Matrix.mul_assoc]
end NLARootBatch.FactoredPerturbation
end
