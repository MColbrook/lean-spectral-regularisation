module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothPrecisionsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
open scoped BigOperators Matrix.Norms.L2Operator
/-- The exact norm-scale loop exponent is charged to the same original-label
bit count. Thus all dyadic norm lookups together cost O(nL). -/
theorem scale_exponents_total {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b ready f : MachineState} (obs : RoundObservation p A base k b ready f)
    (flag : f.indices 114016=2) :
    (∀ i : Fin p.n, NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) i)≤recordBits p.L (weight ready i)) ∧
    (∑ i : Fin p.n, NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) i))≤322*p.n*p.L := by
  have per (i : Fin p.n) : NLARootRealDyadicCount.ceiling (rowLength (physicalW p.n b) i)≤recordBits p.L (weight ready i) := by
    let w:=rowLength (physicalW p.n b) i
    let g:=NLASpectralBounds.nearestGap (physicalValues p.n b) i
    let floor:=(2:ℝ)^(20*Nat.clog 2 (2*p.n))
    have h:= (both_reference_precisions obs flag i).2.1
    have a : 1≤floor := one_le_pow₀ (by norm_num)
    have d : 1≤max 1 g⁻¹ := le_max_left _ _
    have u : 0≤max 1 w := zero_le_one.trans (le_max_left _ _)
    have m : max 1 w ≤ max 1 w*max 1 g⁻¹ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left d u
    have v : 0≤max 1 w*max 1 g⁻¹ := mul_nonneg u (zero_le_one.trans d)
    have h' : w≤(2:ℝ)^recordBits p.L (weight ready i) := (le_max_right 1 w).trans (m.trans
      ((by simpa only [one_mul] using mul_le_mul_of_nonneg_right a v : max 1 w*max 1 g⁻¹≤floor*(max 1 w*max 1 g⁻¹)).trans h))
    by_contra! small
    exact (not_lt_of_ge h') (NLARootRealDyadicCount.ceiling_min w _ small)
  exact ⟨per,(Finset.sum_le_sum (fun i _=>per i)).trans (observed_batch_precision obs flag).1⟩
end NLARootBatch.ReferenceTransport
end
