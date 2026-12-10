module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothPrecisionsWork
public import SpectralRegularisation.Implementation.RootOldPoleScaleLowerWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open Matrix WithLp DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLAResolventCofactorCaps NLARootOldPoleScaleLower
open scoped BigOperators Matrix.Norms.L2Operator
def sourceExponent (n L:ℕ):=L+322*n*L

theorem observed_basis_norms {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s ready f:MachineState}
    (obs:RoundObservation p A base j s ready f) (flag:f.indices 114016=2):
    ‖physicalX p.n s‖≤(2:ℝ)^(sourceExponent p.n p.L) ∧ ‖physicalW p.n s‖≤(2:ℝ)^(sourceExponent p.n p.L) := by
  let M:ℝ:=(2:ℝ)^(322*p.n*p.L)
  have m1:1≤M:=one_le_pow₀ (by norm_num)
  have row (i:Fin p.n):rowLength (physicalW p.n s) i≤M:=by
    have bd:= (both_reference_precisions obs flag i).2.1
    let g:=NLASpectralBounds.nearestGap (physicalValues p.n s) i
    let w:=rowLength (physicalW p.n s) i
    have above:1≤max 1 g⁻¹:=le_max_left _ _
    have w0:0≤max 1 w:=zero_le_one.trans (le_max_left _ _)
    have one:1≤(2:ℝ)^(20*Nat.clog 2 (2*p.n)):=one_le_pow₀ (by norm_num)
    have c:w≤(2:ℝ)^(20*Nat.clog 2 (2*p.n))*(max 1 w*max 1 g⁻¹):=by
      calc
        w≤max 1 w:=le_max_right _ _
        _≤max 1 w*max 1 g⁻¹:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left above w0
        _≤_:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right one (mul_nonneg w0 (zero_le_one.trans above))
    have single:recordBits p.L (weight ready i) ≤ ∑ a:Fin p.n,recordBits p.L (weight ready a):=
      Finset.single_le_sum (f:=fun a:Fin p.n=>recordBits p.L (weight ready a)) (fun x _=>Nat.zero_le _) (Finset.mem_univ i)
    exact (c.trans bd).trans (pow_le_pow_right₀ (by norm_num) (single.trans (observed_batch_precision obs flag).1))
  have x : ‖physicalX p.n s‖≤(p.n:ℝ)*M:=by
    apply operatorNorm_le_card_mul_entry_bound _ _ (zero_le_one.trans m1)
    intro i k
    have coord:‖physicalX p.n s i k‖≤colLength (physicalX p.n s) k:=PiLp.norm_apply_le (toLp 2 (fun i=>physicalX p.n s i k):EuclideanSpace ℂ (Fin p.n)) i
    exact coord.trans ((both_reference_precisions obs flag k).1.2.1.trans m1)
  have w:‖physicalW p.n s‖≤(p.n:ℝ)*M:=by
    apply operatorNorm_le_card_mul_entry_bound _ _ (zero_le_one.trans m1)
    intro i k
    have coord:‖physicalW p.n s i k‖≤rowLength (physicalW p.n s) i:=PiLp.norm_apply_le (toLp 2 (fun j=>physicalW p.n s i j):EuclideanSpace ℂ (Fin p.n)) k
    exact coord.trans (row i)
  have dim:=(level_floors p).1
  have maxNorm:(p.n:ℝ)*M≤(2:ℝ)^sourceExponent p.n p.L:=by
    unfold sourceExponent;rw [pow_add];exact mul_le_mul_of_nonneg_right dim (zero_le_one.trans m1)
  exact ⟨x.trans maxNorm,w.trans maxNorm⟩
end NLARootBatch.ReferenceStarter
end
