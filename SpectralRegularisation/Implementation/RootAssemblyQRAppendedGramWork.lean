module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix
open scoped InnerProduct ComplexConjugate BigOperators
def extendColumns {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n)) :
    Matrix (Fin n) (Fin (k+1)) ℂ:=fun i=>Fin.snoc (A i) (q i)

theorem extended_gram_old {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n)) (i j:Fin k) :
    let B:=extendColumns A q
    (Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i.castSucc j.castSucc=(Aᴴ*A-1:Matrix (Fin k) (Fin k) ℂ) i j:=by
  intro B
  simp [B,extendColumns,Matrix.mul_apply,Matrix.one_apply]

theorem extended_gram_cross {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n)) (i:Fin k) :
    let B:=extendColumns A q
    (Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i.castSucc (Fin.last k)=inner ℂ (WithLp.toLp 2 (fun a=>A a i)) q:=by
  intro B
  simp [B,extendColumns,Matrix.mul_apply,Matrix.one_apply,PiLp.inner_apply,RCLike.inner_apply,mul_comm]

theorem extended_gram_diagonal {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n)) :
    let B:=extendColumns A q
    (Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) (Fin.last k) (Fin.last k)=inner ℂ q q-1:=by
  intro B
  simp only [B,Matrix.sub_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,extendColumns,Fin.snoc_last,Matrix.one_apply_eq,PiLp.inner_apply,RCLike.inner_apply,mul_comm] <;> rfl

theorem extended_gram_upper {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (q:EuclideanSpace ℂ (Fin n))
    (ε:Fin k→ℝ) (tol:ℝ)
    (old:∀ i j:Fin k,i≤j → ‖(Aᴴ*A-1:Matrix (Fin k) (Fin k) ℂ) i j‖≤ε j)
    (cross:∀ i:Fin k,‖inner ℂ (WithLp.toLp 2 (fun a=>A a i)) q‖≤tol)
    (diag:‖inner ℂ q q-1‖≤tol) :
    let B:=extendColumns A q
    ∀ i j:Fin (k+1), i≤j → ‖(Bᴴ*B-1:Matrix (Fin (k+1)) (Fin (k+1)) ℂ) i j‖≤Fin.snoc (α:=fun _:Fin (k+1)=>ℝ) ε tol j:=by
  intro B i j
  refine Fin.lastCases ?_ (fun j=>?_) j
  · intro _
    rw [Fin.snoc_last]
    refine Fin.lastCases ?_ (fun i=>?_) i
    · rw [extended_gram_diagonal]
      exact diag
    · rw [extended_gram_cross]
      exact cross i
  · refine Fin.lastCases ?_ (fun i=>?_) i
    · intro h
      exact (not_le_of_gt (Fin.castSucc_lt_last j) h).elim
    · intro h
      rw [Fin.snoc_castSucc]
      rw [extended_gram_old]
      exact old i j ((Fin.castSucc_le_castSucc_iff).mp h)
end NLARootMixedQR
end
