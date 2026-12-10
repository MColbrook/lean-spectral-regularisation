module

public import SpectralRegularisation.Implementation.RootLocalStagePotentialLogNumericsWork
public import SpectralRegularisation.Implementation.RootLocalStagePotentialParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.PricedIteration
open DeterministicSpectralRegularisation NLARootLocalStagePotential

theorem retained_discriminant_potential (p : Parameters) (x y : Point p.n)
    (nonzero : x.B.charpoly.discr≠0) (proxy : y.E=x.E)
    (keep : (9/10:ℝ)*‖x.B.charpoly.discr‖≤‖y.B.charpoly.discr‖) :
    potential p x-1/4 ≤ potential p y := by
  have old := norm_pos_iff.mpr nonzero
  have gain := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<9/10) old) keep
  rw [Real.log_mul (by norm_num : (9/10:ℝ)≠0) old.ne'] at gain
  unfold potential
  rw [proxy]
  linarith only [gain,log_retention_lower]

/-- Join an actual starter, all accepted pending updates, and the final
corrected reference. The two discriminant tests charge the endpoints
separately even when the proxy changed during the interior updates. -/
theorem corrected_batch_gain (p : Parameters) (acc : accelerated p) (q : ℕ) (x started pending y : Point p.n)
    (inputSimple : x.B.charpoly.discr≠0) (pendingSimple : pending.B.charpoly.discr≠0)
    (starterProxy : started.E=x.E) (correctedProxy : y.E=pending.E)
    (starter : (1-1/(500*(p.n:ℝ)^3))*‖x.B.charpoly.discr‖≤‖started.B.charpoly.discr‖)
    (correct : (9/10:ℝ)*‖pending.B.charpoly.discr‖≤‖y.B.charpoly.discr‖)
    (updates : potential p started+(q:ℝ)*(paperM p.n p.depth:ℝ)/25≤potential p pending) :
    potential p x+(q:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2 ≤ potential p y ∧
      (0<q → potential p x+(q:ℝ)*(paperM p.n p.depth:ℝ)/50≤potential p y) := by
  have n1 : (1:ℝ)≤p.n := by exact_mod_cast (show 1≤p.n by have := p.order;omega)
  have n3 : (1:ℝ)≤(p.n:ℝ)^3 := one_le_pow₀ n1
  have pos : 0<500*(p.n:ℝ)^3 := by positivity
  have tiny : 1/(500*(p.n:ℝ)^3)≤1/10 := (div_le_iff₀ pos).2 (by linarith only [n3])
  have first := retained_discriminant_potential p x started inputSimple starterProxy
    ((mul_le_mul_of_nonneg_right (by linarith only [tiny] : (9/10:ℝ)≤1-1/(500*(p.n:ℝ)^3)) (norm_nonneg _)).trans starter)
  have final := retained_discriminant_potential p pending y pendingSimple correctedProxy correct
  have total : potential p x+(q:ℝ)*(paperM p.n p.depth:ℝ)/25-1/2≤potential p y := by linarith only [first,updates,final]
  refine ⟨total,?_⟩
  intro qpos
  have q1 : (1:ℝ)≤q := by exact_mod_cast qpos
  have m1 : (32768:ℝ)≤paperM p.n p.depth := by exact_mod_cast paperM_accelerated_lower p acc
  have qm := mul_le_mul q1 m1 (by norm_num : (0:ℝ)≤32768) (Nat.cast_nonneg q)
  linarith only [total,qm]
end NLARootBatch.PricedIteration
end
