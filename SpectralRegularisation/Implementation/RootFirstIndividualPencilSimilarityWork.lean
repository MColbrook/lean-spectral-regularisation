module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilAlgebraWork

@[expose] public section

/-! The ordinary-row coordinate convention is converted back to the
actual adjusted update by exact two-sided inverse identities. Standard
mathlib vecMulVec multiplication identities supply this finite algebra. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation Matrix

theorem ordinary_coordinate_similarity {n : ℕ} (X W D : CMatrix n)
    (u vrow : Fin n → ℂ) (hXW : X*W=1) (t : ℂ) :
    X*(D+t • NLARootLocalStagePotential.rowOuter (W.mulVec u) (Matrix.vecMul vrow X))*W=
      X*D*W+t • NLARootLocalStagePotential.rowOuter u vrow := by
  change X*(D+t • Matrix.vecMulVec (W.mulVec u) (Matrix.vecMul vrow X))*W=
    X*D*W+t • Matrix.vecMulVec u vrow
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,Matrix.mulVec_mulVec,
    Matrix.vecMul_vecMul,hXW,Matrix.one_mulVec,Matrix.vecMul_one]

theorem ordinary_rankone_charpoly {n : ℕ} (X W D : CMatrix n)
    (u vrow : Fin n → ℂ) (hXW : X*W=1) (hWX : W*X=1) (t : ℂ) :
    (X*D*W+t • NLARootLocalStagePotential.rowOuter u vrow).charpoly=
      (D+t • NLARootLocalStagePotential.rowOuter (W.mulVec u) (Matrix.vecMul vrow X)).charpoly := by
  rw [←ordinary_coordinate_similarity X W D u vrow hXW t]
  exact conjugate_charpoly _ _ _ hWX

end NLARootFirstIndividualPencil
end
