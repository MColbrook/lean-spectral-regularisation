module

public import SpectralRegularisation.Implementation.RootOldPoleFlatAlgebraWork

@[expose] public section

/-! Actual one-column coordinates for the initial reference. Matrix/vector
L2 norms use the accepted column-operator norm bridge with attribution.
The left row is ordinary; conjugation is discharged from the real flat
words and is never silently inserted into the matrix update. -/
noncomputable section
set_option autoImplicit false
namespace NLARootOldPoleOneColumn
open DeterministicSpectralRegularisation Matrix Polynomial WithLp
  NLARootOldPoleDirections NLARootOldPoleFlatAlgebra
open scoped BigOperators Matrix.Norms.L2Operator

def column {n : ℕ} (q : Fin n → ℂ) : Matrix (Fin n) (Fin 1) ℂ := Matrix.of (fun i _=>q i)

def core (K : ℝ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _=>(K:ℂ))

theorem column_norm {n : ℕ} (q : Fin n → ℂ) :
    ‖column q‖=‖(toLp 2 q : EuclideanSpace ℂ (Fin n))‖ :=
  NLAMatrixVectorNormBridge.column_operator_norm_eq_euclidean (column q)

theorem core_norm (K : ℝ) : ‖core K‖=|K| := by
  rw [NLAMatrixVectorNormBridge.singleton_matrix_norm]
  simp only [core,Matrix.of_apply,Complex.norm_real,Real.norm_eq_abs]

theorem coordinate_update {n : ℕ} (X Y : CMatrix n) (values q : Fin n → ℂ) (K : ℝ)
    (hReal : ∀ i,star (q i)=q i) :
    X*(diagonal values+column q*core K*(column q)ᴴ)*Y=
      X*diagonal values*Y+(K:ℂ) • Matrix.of (fun i j=>(X.mulVec q) i*(Matrix.vecMul q Y) j) := by
  rw [Matrix.mul_add,Matrix.add_mul]
  congr 1
  have hLeft : X*column q=Matrix.of (fun i (_ : Fin 1)=>(X.mulVec q) i) := by
    ext i j
    simp only [Matrix.mul_apply,column,Matrix.of_apply,Matrix.mulVec,dotProduct]
  have hRight : (column q)ᴴ*Y=Matrix.of (fun (_ : Fin 1) j=>(Matrix.vecMul q Y) j) := by
    ext i j
    simp only [Matrix.mul_apply,column,Matrix.conjTranspose_apply,Matrix.of_apply,hReal,
      Matrix.vecMul,dotProduct]
  have hAssoc : X*(column q*core K*(column q)ᴴ)*Y=
      (X*column q)*core K*((column q)ᴴ*Y) := by simp only [Matrix.mul_assoc]
  rw [hAssoc,hLeft,hRight]
  ext i j
  simp [core,Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul]
  ring

theorem flat_coordinate_update {n : ℕ} (B X Y : CMatrix n) (values q : Fin n → ℂ)
    (hB : B=X*diagonal values*Y) (c a b sigma : ℝ) (hc : c≠0)
    (hq : ∀ i,q i=(1:ℂ)/(c:ℂ)) :
    X*(diagonal values+column q*core (sigma*a*b*c^2)*(column q)ᴴ)*Y=
      B+(sigma:ℂ) • outerProduct (rightDirection X a) (leftDirection Y b) := by
  have hReal (i : Fin n) : star (q i)=q i := by rw [hq];simp
  rw [coordinate_update X Y values q (sigma*a*b*c^2) hReal,←hB]
  congr 1
  exact flat_core_update X Y q c a b sigma hc hq

end NLARootOldPoleOneColumn
end
