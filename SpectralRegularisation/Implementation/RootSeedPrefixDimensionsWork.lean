module

public import SpectralRegularisation.Implementation.RootSeedPrefixEigenvectorsWork

@[expose] public section

/-! Explicit equality transports for the finite Euclidean dimension.
These avoid asking simplification to rewrite dependent norm/space instances. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixDimensions
open DeterministicSpectralRegularisation NLAPolynomialDegree Matrix NLAMatrixMemoryRefinement
  NLARootSeedPhysicalGramVector

theorem independent_resize (m n source : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : LinearIndependent ℂ (matrixColumn m source memory)) :
    LinearIndependent ℂ (matrixColumn n source memory) := by
  subst n
  exact h

theorem eigenvectors_resize (m n matrix source nodes : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : ∀ j : Fin m,Matrix.toEuclideanCLM (n:=Fin m) (𝕜:=ℂ) (readMatrix memory matrix m)
      (matrixColumn m source memory j)=readComplex memory nodes j • matrixColumn m source memory j) :
    ∀ j : Fin n,Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ) (readMatrix memory matrix n)
      (matrixColumn n source memory j)=readComplex memory nodes j • matrixColumn n source memory j := by
  subst n
  exact h

end NLARootSeedPrefixDimensions
end
