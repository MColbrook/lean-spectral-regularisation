module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootBatchReferencePrecisionEnvelopeWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWeightScaleWork
public import SpectralRegularisation.Implementation.RootOldPoleRadiusDyadicWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootBatch.ReferencePrecision
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootIndividualReference NLARootRecurrentSelector NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator BigOperators

theorem level_floors (p : Parameters) :
    (p.n:ℝ) ≤ (2:ℝ)^p.L ∧ Nat.clog 2 (2*p.n) ≤ p.L ∧
    p.radius⁻¹ ≤ (2:ℝ)^(42+5*p.L) := by
  have nd : (0:ℝ) ≤ p.n := Nat.cast_nonneg _
  have dp := p.delta_positive
  have dh := p.delta_half
  have nn : 2*(p.n:ℝ) ≤ (2:ℝ)^p.L := by
    apply le_trans _ p.level_cover
    apply (le_div_iff₀ dp).2
    have h := mul_le_mul_of_nonneg_left (show p.delta ≤ 1 by linarith) nd
    nlinarith only [h,nd]
  have rn := radius_small p
  have hr : p.radius ≤ 1 := by norm_num at rn; linarith
  have hl := NLARootOldPoleRadiusDyadic.radius_lower p.delta p.radius (by have := p.order; omega)
    p.level_positive (paperM_bounds p).1 dp (by linarith) p.level_cover p.radius_positive hr p.radius_next
  refine ⟨by linarith, Nat.clog_le_of_le_pow (show 2*p.n ≤ 2^p.L by exact_mod_cast nn), ?_⟩
  simpa using inv_anti₀ (by positivity) hl

/-- Intrinsic precision bounds from the actual flag-two selector. The upper
envelope 2P applies to each of the separately rescaled reference duals. -/
theorem observed_batch_precision {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b ready selected : MachineState} (obs : RoundObservation p A base k b ready selected)
    (flag : selected.indices 114016 = 2) :
    (∑ i : Fin p.n, recordBits p.L (weight ready i)) ≤ 322*p.n*p.L ∧
    (∀ i : Fin p.n, selected.memory (selected.indices 114012 + i) = (weight ready i:ℝ)) ∧
    (∀ i : Fin p.n,
      let P := ‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖
      let gap := NLASpectralBounds.nearestGap (physicalValues p.n b) i
      (2:ℝ)^(20*Nat.clog 2 (2*p.n))*(max 1 (2*P)*max 1 gap⁻¹) ≤
        (2:ℝ)^recordBits p.L (weight ready i)) := by
  have small : totalWeight ready < ready.indices 0 := by
    have decision := obs.result.decision
    rw [flag] at decision
    by_contra! no
    split_ifs at decision <;> omega
  have order : 2 ≤ ready.indices 0 := obs.scan_dimension ▸ p.order
  have mass := small
  rw [NLARootFirstIndividualGain.sum_weights ready p.n obs.scan_dimension,obs.scan_dimension] at mass
  refine ⟨precision_total _ p.level_positive mass,?_,?_⟩
  · intro i
    rw [obs.result.cache.stable.weight_pointer]
    exact obs.result.cache.words i (by rw [obs.scan_dimension]; exact i.isLt)
  · intro i P gap
    have pos := NLASpectralBounds.nearestGap_positive_attained_minimum (physicalValues p.n b)
      obs.injective i (NLASpectralBounds.fin_has_other_index p.order i)
    have gp : 0 < gap := pos.1
    have unit : 1 ≤ P := one_le_basisProjector_norm _ _ obs.left_inverse i
    obtain ⟨j,_,hit⟩ := pos.2.1
    have bounds := NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ obs.left_inverse obs.diagonalization obs.ledger.norm
    have gc : gap ≤ 4 := by
      change NLASpectralBounds.nearestGap _ _ ≤ _
      rw [hit]
      exact (norm_sub_le _ _).trans (by linarith only [bounds i,bounds j])
    have scale := radius_score_from_weight ready i (P/gap) order (by rw [obs.scan_dimension]; exact i.isLt)
      (by rw [obs.radius];exact p.radius_positive) (div_nonneg (by dsimp [P];positivity) gp.le) (obs.scores i)
    rw [obs.radius,obs.scan_dimension] at scale
    have h := level_floors p
    exact precision_envelope p.n p.L (weight ready i) p.radius P gap (2*P) h.1 h.2.1
      p.radius_positive h.2.2 unit le_rfl gp gc scale

end NLARootBatch.ReferencePrecision
end
