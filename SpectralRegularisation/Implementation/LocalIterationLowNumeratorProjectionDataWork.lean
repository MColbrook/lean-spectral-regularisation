module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorGramWork

@[expose] public section

/-! Exact ordinary projection coefficients and residuals. The mathematical
total division convention at a zero column is paired with an actual
zero/nonzero branch in the later RAM producer. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorFactorization
open scoped BigOperators

def vectorPairing {d : ℕ} (u v : Fin d → ℂ) : ℂ := ∑ i,star (u i)*v i

def projectionCoefficients {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ) (j : Fin r) : ℂ :=
  vectorPairing (fun i => U i j) x/(columnSquare U j : ℂ)

def orthogonalResidual {d r : ℕ} (U : Matrix (Fin d) (Fin r) ℂ) (x : Fin d → ℂ) : Fin d → ℂ :=
  fun i => x i-matApply U (projectionCoefficients U x) i

end NLALocalIterationLowNumeratorFactorization
end
