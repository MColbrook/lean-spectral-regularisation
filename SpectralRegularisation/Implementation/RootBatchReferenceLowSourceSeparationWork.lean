module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedGroupPoleBoundsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellSelectionWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootBatch.Packed NLARootBatch.ReferencePrecision
  NLARootBatch.ReferenceTransport NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

/-- This separation applies across different occupied precision groups:
each retained low source has its own reference gap bound. -/
theorem low_source_disk_separation {p:Parameters} {A base:CMatrix p.n} {k r l d τ:ℕ} {first ready selected:MachineState}
    (obs:RoundObservation p A base k first ready selected) (flag:selected.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n first)
    (side:Bool) (label:Fin d↪Fin p.n) (low:∀ i,recordBits p.L (weight ready (label i))≤τ):
    (∀ i,‖sourcePole side D (label i)‖≤2) ∧
    ∀ i j:Fin d,i≠j → ((2:ℝ)^τ)⁻¹≤‖sourcePole side D (label i)-sourcePole side D (label j)‖:=by
  have rad:=NLASeedOriginalCompleteMath.nodes_norm _ _ _ _ obs.left_inverse obs.diagonalization obs.ledger.norm
  constructor
  · intro i;cases side <;> simpa [sourcePole,values] using rad (label i)
  · intro i j distinct
    let gap:=NLASpectralBounds.nearestGap (physicalValues p.n first) (label i)
    let M:=‖basisProjector (physicalX p.n first) (physicalW p.n first) (label i)‖
    have sep:=NLASpectralBounds.nearestGap_positive_attained_minimum (physicalValues p.n first) obs.injective
      (label i) (NLASpectralBounds.fin_has_other_index p.order (label i))
    have h:= (observed_batch_precision obs flag).2.2 (label i)
    change (2:ℝ)^(20*Nat.clog 2 (2*p.n))*(max 1 (2*M)*max 1 gap⁻¹)≤(2:ℝ)^recordBits p.L (weight ready (label i)) at h
    have a:1≤(2:ℝ)^(20*Nat.clog 2 (2*p.n)):=one_le_pow₀ (by norm_num)
    have gm:0≤max 1 gap⁻¹:=zero_le_one.trans (le_max_left ..)
    have step:gap⁻¹≤(2:ℝ)^recordBits p.L (weight ready (label i)):=by
      have h1:=mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) (2*M)) gm
      have h2:=mul_le_mul_of_nonneg_right a (mul_nonneg (zero_le_one.trans (le_max_left (1:ℝ) (2*M))) gm)
      nlinarith only [h,h1,h2,le_max_right (1:ℝ) gap⁻¹]
    have b:gap⁻¹≤(2:ℝ)^τ:=step.trans (pow_le_pow_right₀ (by norm_num) (low i))
    have gpos:0<gap:=sep.1
    have inv:((2:ℝ)^τ)⁻¹≤gap:=by simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr gpos) b
    have neq:label j≠label i:=fun eq=>distinct (label.injective eq).symm
    have dist:=inv.trans (sep.2.2 _ neq)
    cases side
    · simpa [sourcePole,values] using dist
    · simpa [sourcePole,values,←map_sub] using dist
end NLARootBatch.MomentGeometry
end
