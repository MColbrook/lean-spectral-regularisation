module

public import SpectralRegularisation
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAReferenceCauchyPencilCharpoly

def updatedMatrix (n k : ℕ) (lambda : Fin n→ℂ)
    (K : Matrix (Fin k) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin k) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal lambda+R*(K*L)

theorem charpoly_eval_low_rank (n k : ℕ) (lambda : Fin n→ℂ)
    (K : Matrix (Fin k) (Fin k) ℂ) (L : Matrix (Fin k) (Fin n) ℂ)
    (R : Matrix (Fin n) (Fin k) ℂ) (z : ℂ)
    (hAway : ∀i,z≠lambda i) :
    (updatedMatrix n k lambda K L R).charpoly.eval z=
      (∏i,(z-lambda i))*
        Matrix.det (1-(K*L)*Matrix.diagonal (fun i=>(z-lambda i)⁻¹)*R) := by
  let D : Matrix (Fin n) (Fin n) ℂ:=Matrix.scalar (Fin n) z-Matrix.diagonal lambda
  have hDiag : D=Matrix.diagonal (fun i=>z-lambda i) := by
    ext i j
    by_cases h : i=j
    · subst j
      simp [D,Matrix.scalar_apply,Matrix.diagonal_apply]
    · simp [D,Matrix.scalar_apply,Matrix.diagonal_apply,h]
  have hInv : D⁻¹=Matrix.diagonal (fun i=>(z-lambda i)⁻¹) := by
    apply Matrix.inv_eq_right_inv
    rw [hDiag,Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i=j
    · subst j
      simp [Matrix.diagonal_apply,sub_ne_zero.mpr (hAway i)]
    · simp [Matrix.diagonal_apply,hij]
  have hUnit : IsUnit D.det := by
    apply isUnit_iff_ne_zero.mpr
    rw [hDiag,Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _=>sub_ne_zero.mpr (hAway i))
  have hMatrix : Matrix.scalar (Fin n) z-(Matrix.diagonal lambda+R*(K*L))=
      D+(-R)*(K*L) := by
    rw [Matrix.neg_mul]
    dsimp only [D]
    abel
  unfold updatedMatrix
  rw [Matrix.eval_charpoly,hMatrix,Matrix.det_add_mul (-R) (K*L) hUnit,
    hInv,hDiag,Matrix.det_diagonal]
  congr 1
  simp [Matrix.mul_neg,sub_eq_add_neg]

end NLAReferenceCauchyPencilCharpoly
