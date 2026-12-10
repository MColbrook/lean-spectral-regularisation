module

public import SpectralRegularisation.Implementation.RootAssemblyQRAppendedGramWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix
open scoped BigOperators
/-- Append the sum of the two actually computed coefficient vectors and the
same positive scalar used for normalization. The previous columns receive zero
in the last row, so their reconstruction is preserved exactly. -/
def extendTriangular {k:ℕ} (R:Matrix (Fin k) (Fin k) ℂ) (a:EuclideanSpace ℂ (Fin k)) (d:ℝ) :
    Matrix (Fin (k+1)) (Fin (k+1)) ℂ:=
  Fin.lastCases (Fin.snoc (fun _:Fin k=>0) (d:ℂ)) (fun i=>Fin.snoc (R i) (a i))

theorem extendTriangular_upper {k:ℕ} (R:Matrix (Fin k) (Fin k) ℂ) (a:EuclideanSpace ℂ (Fin k)) (d:ℝ)
    (previous:∀ (i j : Fin k), j < i → R i j=0) :
    ∀ (i j : Fin (k+1)), j < i → extendTriangular R a d i j=0:=by
  intro i
  refine Fin.lastCases ?_ (fun i=>?_) i
  · intro j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · intro impossible;exact (lt_irrefl _ impossible).elim
    · intro _;simp [extendTriangular]
  · intro j
    refine Fin.lastCases ?_ (fun j=>?_) j
    · intro impossible;exact (not_lt.mpr (Fin.le_last _) impossible).elim
    · intro h;simpa [extendTriangular] using previous i j ((Fin.castSucc_lt_castSucc_iff).mp h)

theorem previous_reconstruction {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n))
    (R:Matrix (Fin k) (Fin k) ℂ) (a:EuclideanSpace ℂ (Fin k)) (d:ℝ) (i:Fin n) (j:Fin k):
    (extendColumns A q*extendTriangular R a d) i j.castSucc=(A*R) i j:=by
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc,Matrix.mul_apply]
  simp [extendColumns,extendTriangular]

theorem new_reconstruction {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n))
    (R:Matrix (Fin k) (Fin k) ℂ) (a:EuclideanSpace ℂ (Fin k)) (d:ℝ) (i:Fin n):
    (extendColumns A q*extendTriangular R a d) i (Fin.last k)=(A *ᵥ WithLp.ofLp a) i+(d:ℂ)*q i:=by
  rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
  simp [extendColumns,extendTriangular,Matrix.mulVec,dotProduct,mul_comm]
end NLARootMixedQR
end
