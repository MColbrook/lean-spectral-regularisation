module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix
open scoped InnerProduct ComplexConjugate

def sourceColumn {n:ℕ} (A:Matrix (Fin n) (Fin n) ℂ) (i:Fin n):EuclideanSpace ℂ (Fin n):=
  WithLp.toLp 2 (fun r=>A r i)

def matrixRowDual {n:ℕ} (W:Matrix (Fin n) (Fin n) ℂ) (i:Fin n):EuclideanSpace ℂ (Fin n) →L[ℂ] ℂ:=
  innerSL ℂ (sourceColumn Wᴴ i)

theorem matrix_row_evaluation {n:ℕ} (X W:Matrix (Fin n) (Fin n) ℂ) (i j:Fin n):
    matrixRowDual W i (sourceColumn X j)=(W*X) i j:=by
  simp [matrixRowDual,sourceColumn,innerSL_apply_apply,PiLp.inner_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,mul_comm]

theorem matrix_row_norm {n:ℕ} (W:Matrix (Fin n) (Fin n) ℂ) (i:Fin n):
    ‖matrixRowDual W i‖=‖sourceColumn Wᴴ i‖:=innerSL_apply_norm ℂ _

theorem permuted_matrix_duals {n:ℕ} (X W:Matrix (Fin n) (Fin n) ℂ) (e:Equiv.Perm (Fin n)) (inv:W*X=1) (b:Fin n→ℕ)
    (bound:∀ i,‖sourceColumn Wᴴ (e i)‖≤((2^(b i):ℕ):ℝ)):
    (∀ i j,matrixRowDual W (e i) (sourceColumn X (e j))=if i=j then 1 else 0) ∧
    (∀ i,‖matrixRowDual W (e i)‖≤((2^(b i):ℕ):ℝ)):=by
  constructor
  · intro i j
    rw [matrix_row_evaluation,inv,Matrix.one_apply]
    simp
  · intro i
    rw [matrix_row_norm]
    exact bound i

theorem permuted_adjoint_duals {n:ℕ} (X W:Matrix (Fin n) (Fin n) ℂ) (e:Equiv.Perm (Fin n)) (inv:W*X=1) (b:Fin n→ℕ)
    (bound:∀ i,‖sourceColumn X (e i)‖≤((2^(b i):ℕ):ℝ)):
    (∀ i j,matrixRowDual Xᴴ (e i) (sourceColumn Wᴴ (e j))=if i=j then 1 else 0) ∧
    (∀ i,‖matrixRowDual Xᴴ (e i)‖≤((2^(b i):ℕ):ℝ)):=by
  have pair : Xᴴ*Wᴴ=1 := by simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_one] using congrArg Matrix.conjTranspose inv
  exact permuted_matrix_duals Wᴴ Xᴴ e pair b (by simpa using bound)
end NLARootMixedQR
end
