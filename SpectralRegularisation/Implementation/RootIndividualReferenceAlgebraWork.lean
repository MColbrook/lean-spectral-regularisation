module

public import SpectralRegularisation.Implementation.RootOldPoleOneColumnWork
public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateSpectraWork

@[expose] public section

/-! Rank-one reference data for a complex phase. The stored right
coordinate is a column. The stored left coordinate is an ordinary row,
so its normalized column is conjugated exactly once. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix WithLp DeterministicSpectralRegularisation NLARootOldPoleOneColumn
  NLARootFirstIndividualPhase NLARootLocalStagePotential
open scoped BigOperators Matrix.Norms.L2Operator

def scalarCore (z : ℂ) : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of (fun _ _=>z)

def normalizedColumn {n : ℕ} (x : Fin n→ℂ) (a : ℝ) := column (fun i=>x i/(a:ℂ))

def normalizedRow {n : ℕ} (x : Fin n→ℂ) (a : ℝ) := column (fun i=>star (x i/(a:ℂ)))

theorem scalar_norm (z : ℂ) : ‖scalarCore z‖=‖z‖ := NLAMatrixVectorNormBridge.singleton_matrix_norm _

theorem singleton_gram {n : ℕ} (Q : Matrix (Fin n) (Fin 1) ℂ) :
    Qᴴ*Q=diagonal (fun _ : Fin 1=>((‖Q‖^2:ℝ):ℂ)) := by
  ext i j
  have ij : i=j := Subsingleton.elim _ _
  subst j
  simp only [Matrix.diagonal_apply_eq,Matrix.mul_apply,Matrix.conjTranspose_apply]
  rw [NLAMatrixVectorNormBridge.column_operator_norm_eq_euclidean,EuclideanSpace.norm_sq_eq]
  push_cast
  apply Finset.sum_congr rfl
  intro k _
  have iz : i=0:=Subsingleton.elim _ _
  subst i
  have h : star (Q k 0)*Q k 0=(Complex.normSq (Q k 0):ℂ) := by
    apply Complex.ext <;> simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  simpa only [Complex.normSq_eq_norm_sq,Complex.ofReal_pow] using h

theorem coordinates_core {n : ℕ} (x y : Fin n→ℂ) (a b : ℝ) (ha : a≠0) (hb : b≠0) (t : ℂ) :
    normalizedColumn x a*scalarCore (t*(a:ℂ)*(b:ℂ))*(normalizedRow y b)ᴴ =
      t • rowOuter x y := by
  have ha' := Complex.ofReal_ne_zero.mpr ha
  have hb' := Complex.ofReal_ne_zero.mpr hb
  ext i j
  simp [normalizedColumn,normalizedRow,column,scalarCore,Matrix.mul_apply,Matrix.conjTranspose_apply,
    rowOuter,Matrix.smul_apply,smul_eq_mul]
  field_simp

theorem transport_outer {n : ℕ} (X W : CMatrix n) (u v : Fin n→ℂ) :
    rowOuter (W.mulVec u) (vecMul v X)=W*rowOuter u v*X := by
  ext i j
  simp only [rowOuter,Matrix.mul_apply,Matrix.mulVec,Matrix.vecMul,dotProduct,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro m _
  ring

theorem reference_matrix {n : ℕ} (B X W : CMatrix n) (l u v : Fin n→ℂ) (a b : ℝ)
    (ha : 0<a) (hb : 0<b) (t : ℂ) (xw : X*W=1) (diag : B=X*diagonal l*W) :
    B+t • rowOuter u v=X*(diagonal l+normalizedColumn (W.mulVec u) a*
      scalarCore (t*(a:ℂ)*(b:ℂ))*(normalizedRow (vecMul v X) b)ᴴ)*W := by
  rw [coordinates_core _ _ _ _ ha.ne' hb.ne',transport_outer,Matrix.mul_add,Matrix.add_mul,←diag,
    Matrix.mul_smul,Matrix.smul_mul]
  congr 2
  calc
    rowOuter u v = (X*W)*rowOuter u v*(X*W) := by rw [xw,one_mul,mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

end NLARootIndividualReference
end
