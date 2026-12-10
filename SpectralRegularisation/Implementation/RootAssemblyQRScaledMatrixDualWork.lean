module

public import SpectralRegularisation.Implementation.RootAssemblyQRMatrixDualSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix
open scoped InnerProduct ComplexConjugate

def adjointScaledColumn {n:ℕ} (W:Matrix (Fin n) (Fin n) ℂ) (d:Fin n→ℝ) (i:Fin n):EuclideanSpace ℂ (Fin n):=
  ((d i:ℂ)⁻¹) • sourceColumn Wᴴ i

def adjointScaledDual {n:ℕ} (X:Matrix (Fin n) (Fin n) ℂ) (d:Fin n→ℝ) (i:Fin n):EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ:=
  (d i:ℂ) • matrixRowDual Xᴴ i

theorem scaled_column_entry {n:ℕ} (W:Matrix (Fin n) (Fin n) ℂ) (d:Fin n→ℝ) (i j:Fin n):
    adjointScaledColumn W d i j=star (W i j)/(d i:ℂ):=by
  change ((d i:ℂ)⁻¹)*star (W i j)=_
  rw [div_eq_mul_inv,mul_comm]

theorem unscaled_row_norm {n:ℕ} (W:Matrix (Fin n) (Fin n) ℂ) (i:Fin n):
    ‖matrixRowDual W i‖=‖(WithLp.toLp 2 (fun j=>W i j):EuclideanSpace ℂ (Fin n))‖:=by
  rw [matrix_row_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp [sourceColumn,EuclideanSpace.norm_sq_eq,Matrix.conjTranspose_apply]

theorem scaled_matrix_duals {n:ℕ} (X W:Matrix (Fin n) (Fin n) ℂ) (e:Equiv.Perm (Fin n))
    (d:Fin n→ℝ) (positive:∀ i,0<d i) (inv:W*X=1):
    (∀ i j,adjointScaledDual X d (e i) (adjointScaledColumn W d (e j))=if i=j then 1 else 0) ∧
    (∀ i,‖adjointScaledDual X d (e i)‖=d (e i)*‖sourceColumn X (e i)‖):=by
  have pair:Xᴴ*Wᴴ=1:=by simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose inv
  constructor
  · intro i j
    have eq:=matrix_row_evaluation Wᴴ Xᴴ (e i) (e j)
    rw [pair,Matrix.one_apply] at eq
    by_cases ij:i=j
    · subst j
      have ne:(d (e i):ℂ)≠0:=by exact_mod_cast (positive (e i)).ne'
      simp [adjointScaledDual,adjointScaledColumn,eq,ne]
    · have sep:e i≠e j:=e.injective.ne ij
      simp [adjointScaledDual,adjointScaledColumn,eq,sep,ij]
  · intro i
    simp [adjointScaledDual,norm_smul,matrix_row_norm,abs_of_pos (positive _)]
end NLARootMixedQR
end
