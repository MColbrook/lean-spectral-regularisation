module

public import SpectralRegularisation.Implementation.RootBatchScaledMeasuredSignsWork
public import SpectralRegularisation.Implementation.RootBatchSelectedTargetEuclideanWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
theorem real_sign_conjugation {n : ℕ} (x : Fin n→ℂ) (sigma : Fin n→ℝ)
    (good : (∑ j,Complex.normSq (x j))≤4*Complex.normSq (∑ j,(sigma j:ℂ)*x j)) :
    (∑ j,Complex.normSq (star (x j)))≤4*Complex.normSq (∑ j,(sigma j:ℂ)*star (x j)) :=by
  have eq : (∑ j,(sigma j:ℂ)*star (x j))=star (∑ j,(sigma j:ℂ)*x j):=by
    simp [star_sum,star_mul',Complex.star_def,mul_comm]
  have hns (z : ℂ) : Complex.normSq (star z)=Complex.normSq z:=Complex.normSq_conj z
  rw [eq,hns];simp_rw [hns];exact good

theorem conjugated_direction_signs {m n k : ℕ} (l r : Fin n→Fin m→ℂ) (mem : ℕ→ℝ)
    (h : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) l r mem k) :
    ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) (fun j i=>star (l j i)) (fun j i=>star (r j i)) mem k :=by
  classical
  refine ⟨h.witness,h.scaled,h.leftSigns,h.rightSigns,h.entries,h.normLeft,h.normRight,?_⟩
  refine h.retained.trans (Finset.sum_le_sum (fun i _=>?_))
  split_ifs with good both both
  · rfl
  · exact (both ⟨real_sign_conjugation _ _ good.1,real_sign_conjugation _ _ good.2⟩).elim
  · norm_num
  · rfl

theorem normalized_row_positive {n : ℕ} (n1 : 1≤n) (v exact : EuclideanSpace ℂ (Fin n))
    (scale : (1/2:ℝ)≤‖exact‖) (error : ‖v-exact‖≤1/(10000*(n:ℝ)^4)) :
    0<∑ j : Fin n,Complex.normSq (v j) :=by
  classical
  have nr : (1:ℝ)≤n:=by exact_mod_cast n1
  have big : (1:ℝ)≤(n:ℝ)^4:=one_le_pow₀ nr
  have lim : 1/(10000*(n:ℝ)^4)<(1/2:ℝ):=by apply (div_lt_div_iff₀ (by positivity) (by norm_num)).mpr;linarith
  have nz : v≠0:=by
    intro h;rw [h,zero_sub,norm_neg] at error;linarith
  have one : ∃ j : Fin n,v j≠0:=by
    by_contra! no;apply nz;ext j;simpa using no j
  obtain ⟨j,hj⟩:=one
  exact Finset.sum_pos' (fun _ _=>Complex.normSq_nonneg _) ⟨j,Finset.mem_univ _,Complex.normSq_pos.mpr hj⟩
end NLARootBatch.Packed
end
