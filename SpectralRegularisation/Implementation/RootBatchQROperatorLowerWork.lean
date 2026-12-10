module

public import SpectralRegularisation.Implementation.RootBatchOriginalQRPanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation Matrix
open scoped Matrix.Norms.L2Operator

theorem qr_gram_op_norm {n : ℕ} (n1 : 1≤n) (G : Matrix (Fin n) (Fin n) ℂ)
    (entries : ∀ i j,‖G i j‖≤1/(16*(n:ℝ))) : ‖G‖≤1/16 :=by
  have np : (0:ℝ)<n:=by exact_mod_cast (show 0<n by omega)
  have frob : frobeniusSquared G≤1/256:=by
    unfold frobeniusSquared
    calc
      _ ≤ ∑ _ : Fin n,∑ _ : Fin n,(1/(16*(n:ℝ)))^2:=
        Finset.sum_le_sum (fun i _=>Finset.sum_le_sum (fun j _=>pow_le_pow_left₀ (norm_nonneg _) (entries i j) 2))
      _ = 1/256:=by simp;field_simp;ring
  have sq:=(operatorNorm_square_le_frobeniusSquared G).trans frob
  nlinarith [norm_nonneg G]

theorem qr_operator_lower {n : ℕ} (n1 : 1≤n) (Q : Matrix (Fin n) (Fin n) ℂ)
    (gram : ‖Qᴴ*Q-1‖≤1/16) (u : EuclideanSpace ℂ (Fin n)) :
    (3/4:ℝ)*‖u‖≤‖Matrix.toEuclideanCLM (𝕜:=ℂ) Q u‖ :=by
  let T:=Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℂ)
  letI : Nonempty (Fin n):=⟨⟨0,by omega⟩⟩
  have one : ‖(1 : Matrix (Fin n) (Fin n) ℂ)‖≤1:=by simp
  have prod : ‖Qᴴ*Q‖≤1/16+1:=by
    have e:=norm_add_le (Qᴴ*Q-1) (1 : Matrix (Fin n) (Fin n) ℂ)
    rw [sub_add_cancel] at e;linarith
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at prod
  have bound : ‖Qᴴ‖≤5/4:=by rw [Matrix.l2_opNorm_conjTranspose];nlinarith [norm_nonneg Q]
  have h₁ : ‖(T (Qᴴ*Q-1)) u‖≤(1/16:ℝ)*‖u‖:=by
    apply ((T (Qᴴ*Q-1)).le_opNorm u).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Matrix.l2_opNorm_toEuclideanCLM _).le.trans gram
  have h₂ : ‖T Qᴴ (T Q u)‖≤(5/4:ℝ)*‖T Q u‖:=by
    apply ((T Qᴴ).le_opNorm (T Q u)).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    exact (Matrix.l2_opNorm_toEuclideanCLM _).le.trans bound
  have decomp : (T (Qᴴ*Q-1)) u=T Qᴴ (T Q u)-u:=by simp [T,map_sub,map_mul]
  rw [decomp] at h₁
  have tr:=norm_sub_le (T Qᴴ (T Q u)) (T Qᴴ (T Q u)-u)
  rw [sub_sub_cancel] at tr
  change (3/4:ℝ)*‖u‖≤‖T Q u‖
  linarith
end NLARootBatch.Packed
end
