module

public import SpectralRegularisation.Implementation.RootBatchGatherTrueMassWork

@[expose] public section

/-! Factor the nominal overlap for the physical real directions through
the two selected true cofactor vectors. The right sign vector has real
entries even though the eigenvectors and the pairing are complex. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAMatrixVectorNormBridge NLAPolynomialProjectorBounds
open scoped Matrix.Norms.L2Operator

theorem normed_inner {n : ℕ} (x u : EuclideanSpace ℂ (Fin n)) :
    ‖inner ℂ (((‖x‖⁻¹:ℝ):ℂ) • x) u‖ = ‖x‖⁻¹ * ‖inner ℂ x u‖ := by
  rw [inner_smul_left,norm_mul]
  change ‖star (((‖x‖⁻¹:ℝ):ℂ))‖*_= _
  rw [norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]

theorem overlap_smul {n : ℕ} (a : ℂ) (P : CMatrix n) (u v : Fin n→ℂ) :
    projectorOverlap (a • P) u v=a*projectorOverlap P u v := by
  unfold projectorOverlap
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  simp [mul_comm,mul_left_comm,mul_assoc]

theorem nominal_factor {n : ℕ} (x : Matrix (Fin n) (Fin 1) ℂ) (y : Matrix (Fin 1) (Fin n) ℂ)
    (u v : EuclideanSpace ℂ (Fin n)) (vr : ∀ i,star (v i)=v i) :
    projectorOverlap (Matrix.vecMulVec (fun i=>x i 0) (fun j=>y 0 j)) (fun j=>u j) (fun i=>v i)=
      inner ℂ (colVec x) v * inner ℂ (rowVec y) u := by
  simp only [projectorOverlap,Matrix.vecMulVec_apply,rowVec,colVec,PiLp.inner_apply,RCLike.inner_apply,
    starRingEnd_apply,star_star,vr]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl;intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  ring

theorem dyadic_square {n k : ℕ} (hn : 1≤n) (h : scalingWitness true n k) : (2^k:ℝ)^2≤4*n := by
  have bound : (2^k:ℕ)^2≤4*n:=by
    rcases k with _|k
    · simp;omega
    · have lt := h.2.1 k (Nat.lt_succ_self _)
      rw [pow_succ 2 k,mul_pow]
      omega
  exact_mod_cast bound

end NLARootBatch.Gather
end
