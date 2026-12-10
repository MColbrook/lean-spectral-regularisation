module

public import SpectralRegularisation.Implementation.RootBatchConjugateSignWitnessWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
def conjugateVector {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) : EuclideanSpace ℂ (Fin n):=
  WithLp.toLp 2 (fun i=>star (v i))
theorem conjugate_vector_distance {n : ℕ} (a b : EuclideanSpace ℂ (Fin n)) :
    ‖conjugateVector a-conjugateVector b‖=‖a-b‖:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl;intro i _
  change ‖star (a i)-star (b i)‖^2=‖a i-b i‖^2
  rw [←star_sub,norm_star]
theorem conjugated_left_direction_signs {m n k : ℕ} (l r : Fin n→Fin m→ℂ) (mem : ℕ→ℝ)
    (h : ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) l r mem k) :
    ComputedSignDirections true (fun _ : Fin m=>(1:ℝ)) (fun j i=>star (l j i)) r mem k:=by
  classical
  refine ⟨h.witness,h.scaled,h.leftSigns,h.rightSigns,h.entries,h.normLeft,h.normRight,?_⟩
  refine h.retained.trans (Finset.sum_le_sum (fun i _=>?_))
  split_ifs with good both both
  · rfl
  · exact (both ⟨real_sign_conjugation _ _ good.1,good.2⟩).elim
  · norm_num
  · rfl
end NLARootBatch.Packed
end
