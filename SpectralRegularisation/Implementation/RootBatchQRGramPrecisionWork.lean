module

public import SpectralRegularisation.Implementation.RootBatchQROperatorLowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation Matrix
open scoped Matrix.Norms.L2Operator
theorem qr_precision_small {N b : ℕ} (n1 : 1≤N) (budget : (2*N)^4≤2^b) :
    1/(groupScale b)^2≤1/(16*(N:ℝ)) :=by
  have nr : (1:ℝ)≤N:=by exact_mod_cast n1
  have low : ((2:ℝ)*N)^4≤groupScale b:=by unfold groupScale;exact_mod_cast budget
  have p : (N:ℝ)≤(N:ℝ)^4:=by simpa only [pow_one] using pow_le_pow_right₀ nr (by decide : 1≤4)
  have big : 16*(N:ℝ)≤groupScale b:=by rw [mul_pow] at low;norm_num at low;linarith
  have ge : 1≤groupScale b:=by linarith
  have power : groupScale b≤(groupScale b)^2:=by simpa only [pow_one] using pow_le_pow_right₀ ge (by decide : 1≤2)
  exact one_div_le_one_div_of_le (by positivity) (big.trans power)

theorem qr_upper_gram_small {N : ℕ} (N1 : 1≤N) (Q : Matrix (Fin N) (Fin N) ℂ) (b : Fin N→ℕ)
    (budget : ∀ j,(2*N)^4≤2^(b j)) (upper : ∀ i j,i≤j → ‖(Qᴴ*Q-1) i j‖≤1/(groupScale (b j))^2) :
    ‖Qᴴ*Q-1‖≤1/16 :=by
  apply qr_gram_op_norm N1
  intro i j
  rcases le_total i j with ij|ji
  · exact (upper i j ij).trans (qr_precision_small N1 (budget j))
  · have sym : (Qᴴ*Q-1).IsHermitian:=(Matrix.isHermitian_conjTranspose_mul_self Q).sub Matrix.isHermitian_one
    rw [←sym.apply i j,norm_star];exact (upper j i ji).trans (qr_precision_small N1 (budget i))

theorem final_basis_applied (a : MachineState) (left : Bool) (N count : ℕ) (gs : ℕ→SelectedGroup)
    (q : ℕ→ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ) :
    Matrix.toEuclideanCLM (𝕜:=ℂ) (finalBasisMatrix N basis) (triangularCoordinates a left N count gs q)=
      representedTarget a left N count gs q basis :=by
  unfold triangularCoordinates representedTarget
  rw [Matrix.toEuclideanCLM_toLp]
  apply congrArg (WithLp.toLp 2);funext i
  unfold Matrix.mulVec dotProduct finalBasisMatrix referenceDot
  rw [←Fin.sum_univ_eq_sum_range]

theorem mixed_qr_well {N count : ℕ} (N1 : 1≤N) (a : MachineState) (left : Bool)
    (gs : ℕ→SelectedGroup) (q : ℕ→ℕ→ℕ) (basis : Bool→ℕ→ℕ→ℝ) (b : Fin N→ℕ)
    (budget : ∀ j,(2*N)^4≤2^(b j))
    (upper : ∀ i j,i≤j → ‖((finalBasisMatrix N basis)ᴴ*(finalBasisMatrix N basis)-1) i j‖≤1/(groupScale (b j))^2) :
    (3/4:ℝ)*‖triangularCoordinates a left N count gs q‖≤‖representedTarget a left N count gs q basis‖:=by
  rw [←final_basis_applied]
  exact qr_operator_lower N1 _ (qr_upper_gram_small N1 _ b budget upper) _
end NLARootBatch.Packed
end
