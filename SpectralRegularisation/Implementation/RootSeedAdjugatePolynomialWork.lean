module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixWork
public import Mathlib.Algebra.Polynomial.Div

@[expose] public section

/-! Polynomial adjugate coefficients from Mathlib's monic division formula.
Reuses Matrix.mul_adjugate, matPolyEquiv and
Polynomial.coeff_divByMonic_X_sub_C, with their upstream attribution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedAdjugatePolynomial
open DeterministicSpectralRegularisation Polynomial Matrix Finset

def adjugatePolynomial {n : ℕ} (H : CMatrix n) : (CMatrix n)[X] :=
  matPolyEquiv (Matrix.adjugate (Matrix.charmatrix H))

theorem adjugatePolynomial_eq_divByMonic {n : ℕ} (H : CMatrix n) :
    adjugatePolynomial H =
      H.charpoly.map (algebraMap ℂ (CMatrix n)) /ₘ (X-C H) := by
  have hh := congrArg (matPolyEquiv : Matrix (Fin n) (Fin n) ℂ[X] → (CMatrix n)[X])
    (Matrix.mul_adjugate (Matrix.charmatrix H))
  have hm : (X-C H)*adjugatePolynomial H =
      H.charpoly.map (algebraMap ℂ (CMatrix n)) := by
    simpa only [map_mul,Matrix.matPolyEquiv_charmatrix,matPolyEquiv_smul_one,
      adjugatePolynomial,Matrix.charpoly] using hh
  rw [← hm,Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_sub_C H)]

theorem adjugatePolynomial_coefficient {n : ℕ} (H : CMatrix n) (j : ℕ) :
    (adjugatePolynomial H).coeff j =
      ∑ i ∈ Finset.Icc (j+1) n, H.charpoly.coeff i • H^(i-(j+1)) := by
  by_cases hn : n=0
  · subst n; exact Subsingleton.elim _ _
  letI : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  rw [adjugatePolynomial_eq_divByMonic,Polynomial.coeff_divByMonic_X_sub_C]
  rw [Polynomial.natDegree_map_eq_of_injective (algebraMap ℂ (CMatrix n)).injective]
  simp only [Matrix.charpoly_natDegree_eq_dim,Fintype.card_fin,
    Polynomial.coeff_map,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one]

end NLARootSeedAdjugatePolynomial
end
