module

public import SpectralRegularisation.Implementation.RootSeedPrefixUWTTransferWork

@[expose] public section

/-! Equality transport for finite matrix and node certificates. Every
result is proved by identifying the two natural dimensions explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixJitterDimensions
open DeterministicSpectralRegularisation NLAPolynomialDegree NLAMatrixMemoryRefinement Matrix Polynomial
open scoped Matrix.Norms.L2Operator BigOperators

theorem upper_resize (m n base : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : (readMatrix memory base m).IsUpperTriangular) : (readMatrix memory base n).IsUpperTriangular := by
  subst n
  exact h

theorem order_resize (m n base : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : Monotone (fun j : Fin m=>(readMatrix memory base m j j).re)) :
    Monotone (fun j : Fin n=>(readMatrix memory base n j j).re) := by
  subst n
  exact h

theorem matrix_difference_resize (m n left right : ℕ) (hmn : m=n) (a b : ℕ → ℝ) (bound : ℝ)
    (h : ‖readMatrix a left m-readMatrix b right m‖ ≤ bound) :
    ‖readMatrix a left n-readMatrix b right n‖ ≤ bound := by
  subst n
  exact h

theorem nodes_diagonal_resize (m n matrix nodes : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : ∀ j : Fin m,readComplex memory nodes j=readMatrix memory matrix m j j) :
    ∀ j : Fin n,readComplex memory nodes j=readMatrix memory matrix n j j := by
  subst n
  exact h

theorem nodes_injective_resize (m n nodes : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : Function.Injective (fun j : Fin m=>readComplex memory nodes j)) :
    Function.Injective (fun j : Fin n=>readComplex memory nodes j) := by
  subst n
  exact h

theorem gap_resize (m n nodes : ℕ) (hmn : m=n) (memory : ℕ → ℝ) (step : ℝ)
    (h : ∀ i j : Fin m,i≠j → step ≤ ‖readComplex memory nodes i-readComplex memory nodes j‖) :
    ∀ i j : Fin n,i≠j → step ≤ ‖readComplex memory nodes i-readComplex memory nodes j‖ := by
  subst n
  exact h

theorem charpoly_resize (m n matrix nodes : ℕ) (hmn : m=n) (memory : ℕ → ℝ)
    (h : (readMatrix memory matrix m).charpoly=∏ j : Fin m,(X-C (readComplex memory nodes j))) :
    (readMatrix memory matrix n).charpoly=∏ j : Fin n,(X-C (readComplex memory nodes j)) := by
  subst n
  exact h

end NLARootSeedPrefixJitterDimensions
end
