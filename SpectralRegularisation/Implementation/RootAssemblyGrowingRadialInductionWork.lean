module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingStarterEvaluationWork
public import SpectralRegularisation.Implementation.RootOldPoleReferenceDistanceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.ReferenceStarter
open Matrix Polynomial DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootOldPoleSeparation NLARootOldPoleEnvelopeAlgebra

/-- Each radial choice incurs one additive bit loss. The bound remains at the
starting exponent plus j paid losses, even for arbitrarily small field inputs. -/
theorem repeated_evaluation_floor (start step:ℕ) (value:ℕ→ℝ)
    (base:((2:ℝ)^start)⁻¹≤value 0) (each:∀ k,value k/(2:ℝ)^step≤value (k+1)):
    ∀ j,((2:ℝ)^(start+j*step))⁻¹≤value j:=by
  intro j
  induction j with
  | zero => simpa using base
  | succ j ih =>
    rw [Nat.succ_mul,←Nat.add_assoc,pow_add,_root_.mul_inv_rev]
    simpa [div_eq_mul_inv,mul_comm] using (div_le_div_of_nonneg_right ih (by positivity:(0:ℝ)≤(2:ℝ)^step)).trans (each j)

/-- Once the true current characteristic evaluations have a dyadic floor,
the reciprocal root-to-reference distances use at most two extra bits per
other eigenvalue. This applies to the current true factorization. -/
theorem distances_from_evaluations {n a h:ℕ} (P:Polynomial ℂ) (nodes roots:Fin n→ℂ)
    (factor:P=∏ j,(Polynomial.X-Polynomial.C (roots j)))
    (np:∀ i,‖nodes i‖≤2) (rp:∀ i,‖roots i‖≤2)
    (evals:∀ i,((2:ℝ)^a)⁻¹≤‖P.eval (nodes i)‖) (room:a+2*(n-1)≤h):
    ∀ i j,roots i≠nodes j ∧ ‖roots i-nodes j‖⁻¹≤(2:ℝ)^h:=by
  intro i j
  have up:=eval_product_upper P roots factor (nodes j) (np j) rp i
  have big:((2:ℝ)^a)⁻¹/(4:ℝ)^(n-1)≤‖nodes j-roots i‖:=
    (div_le_iff₀ (by positivity)).mpr ((evals j).trans up)
  have den:(4:ℝ)^(n-1)≤(2:ℝ)^(2*(n-1)):=by rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_mul]
  have tiny:=NLARootOldPoleDyadicScale.div_lower_dyadic ((2:ℝ)^a)⁻¹ ((4:ℝ)^(n-1)) a (2*(n-1)) le_rfl (by positivity) den
  rw [norm_sub_rev] at big
  exact ⟨sub_ne_zero.mp (norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (tiny.trans big))),reciprocal_distance_upper _ _ _ (tiny.trans big) room⟩
end NLARootBatch.ReferenceStarter
end
