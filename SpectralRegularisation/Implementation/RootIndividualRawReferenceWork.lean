module

public import SpectralRegularisation.Implementation.RootIndividualReferenceAlgebraWork
public import SpectralRegularisation.Implementation.RootOldPoleRootGeometryWork

@[expose] public section

/-! Characteristic-polynomial and root-machine semantics in rank one.
The inputs are the original, unnormalized complex coordinate column and
ordinary row. They need no second conjugation table or rescaling. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootOldPoleOneColumn
  NLAFFTClientReferenceCauchyPencilCharpolyValues NLAIndividualMatrixVector NLAMatrixMemoryRefinement
open scoped BigOperators Matrix.Norms.L2Operator

theorem raw_represented (n l k y x : ℕ) (m : ℕ→ℝ) (t : ℂ) (core : NLAPolynomialDegree.readComplex m k 0=t) :
    representedMatrix n 1 l k y x m =
      diagonal (readVector n m l)+t • rowOuter (readVector n m x) (readVector n m y) := by
  unfold representedMatrix NLAReferenceCauchyPencilCharpoly.updatedMatrix
  congr 1
  ext i j
  change ((rightMatrix n 1 x m)*(smallMatrix 1 k m*leftMatrix n 1 y m)) i j=_
  simp [Matrix.mul_apply,smallMatrix,leftMatrix,rightMatrix,core,readVector,rowOuter,
    Matrix.smul_apply,smul_eq_mul]
  ring

theorem raw_similarity {n : ℕ} (B X W : CMatrix n) (vals u row : Fin n→ℂ)
    (xw : X*W=1) (old : B=X*diagonal vals*W) (t : ℂ) :
    X*(diagonal vals+t • rowOuter (W.mulVec u) (vecMul row X))*W=B+t • rowOuter u row := by
  rw [transport_outer,Matrix.mul_add,Matrix.add_mul,←old,Matrix.mul_smul,Matrix.smul_mul]
  congr 2
  calc
    _ = (X*W)*rowOuter u row*(X*W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [xw,one_mul,mul_one]

end NLARootIndividualReference
end
