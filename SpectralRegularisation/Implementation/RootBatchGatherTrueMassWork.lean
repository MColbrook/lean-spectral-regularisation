module

public import SpectralRegularisation.Implementation.RootBatchGatherSourceSignsWork
public import SpectralRegularisation.Implementation.RootBatchSignMassWork

@[expose] public section

/-! Transform the already computed left and right cofactor observations
to unit-vector error bounds at the matched true roots. The conjugation
here records the convention for the first argument of the complex inner
product. All sign directions remain the real words of the executed code. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLAResolventTrueVectors
  NLARootGeneralCandidate NLAResolventVectorAccuracy NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

def rowVec {n : ℕ} (a : Matrix (Fin 1) (Fin n) ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun j=>star (a 0 j))

def colVec {n : ℕ} (a : Matrix (Fin n) (Fin 1) ℂ) : EuclideanSpace ℂ (Fin n) :=
  toLp 2 (fun j=>star (a j 0))

theorem row_norm {n : ℕ} (a : Matrix (Fin 1) (Fin n) ℂ) : ‖rowVec a‖=‖a‖ := by
  rw [row_operator_norm_eq_euclidean]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,rowVec,PiLp.toLp_apply,norm_star]

theorem col_norm {n : ℕ} (a : Matrix (Fin n) (Fin 1) ℂ) : ‖colVec a‖=‖a‖ := by
  rw [column_operator_norm_eq_euclidean]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq,colVec,PiLp.toLp_apply,norm_star]

theorem row_sub {n : ℕ} (a b : Matrix (Fin 1) (Fin n) ℂ) : rowVec a-rowVec b=rowVec (a-b) := by
  ext j;simp [rowVec,star_sub]

theorem col_sub {n : ℕ} (a b : Matrix (Fin n) (Fin 1) ℂ) : colVec a-colVec b=colVec (a-b) := by
  ext j;simp [colVec,star_sub]

theorem mass_at_true_nodes {n m k : ℕ} (D : SourceData n 1 1) (z : Fin n→ℂ) (ids : Fin m→Fin n)
    (near : ∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*n)) (mem : ℕ→ℝ)
    (signs : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ))
      (fun j i=>sourceLeft D (z (ids i)) 0 0 j) (fun j i=>sourceRight D (z (ids i)) 0 j 0) mem k) :
    let l:=fun i=>rowVec (sourceLeft D (D.μ (ids i)) 0)
    let r:=fun i=>colVec (sourceRight D (D.μ (ids i)) 0)
    (m:ℝ)/25≤∑ i : Fin m,if
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily l l i) (storedOutputDirection n mem (scaledOutputBase m n))‖ ∧
      1/(16*(2^k:ℝ))≤‖inner ℂ (scaledFamily r r i) (storedOutputDirection n mem (scaledOutputBase m n+n))‖
      then (1:ℝ) else 0 := by
  intro l r
  let l' : Fin m→EuclideanSpace ℂ (Fin n):=fun i=>rowVec (sourceLeft D (z (ids i)) 0)
  let r' : Fin m→EuclideanSpace ℂ (Fin n):=fun i=>colVec (sourceRight D (z (ids i)) 0)
  let pick:=rankOnePick D z
  have data (i : Fin m):=source_resolvent_vector_accuracy D (ids i) (z (ids i)) (near _) 0 0 0 0
    (pick.rightMax (ids i)) (pick.leftMax (ids i))
  have ev (i : Fin m):=selected_true_eigenvectors D (ids i) (z (ids i)) (near _) 0 0 0 0
    (pick.rightMax (ids i)) (pick.leftMax (ids i))
  apply paired_actual_mass (by have:=D.dimension;omega) l' r' l r mem
  · simpa only [l',r',rowVec,colVec,PiLp.toLp_apply,star_star] using signs
  · intro i
    apply norm_pos_iff.mp
    exact (row_norm _).symm ▸ norm_pos_iff.mpr (ev i).2.1
  · intro i
    apply norm_pos_iff.mp
    exact (col_norm _).symm ▸ norm_pos_iff.mpr (ev i).1
  · intro i
    dsimp only [l',l];rw [row_sub,row_norm,row_norm];exact (data i).2.1.le
  · intro i
    dsimp only [r',r];rw [col_sub,col_norm,col_norm];exact (data i).1.le

end NLARootBatch.Gather
end
