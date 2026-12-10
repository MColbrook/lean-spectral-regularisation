module

public import SpectralRegularisation.Implementation.RootBatchReferenceBothPrecisionsWork
public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups
open scoped BigOperators Matrix.Norms.L2Operator

theorem sorted_dual_bounds {p:Parameters} {A base:CMatrix p.n} {k:ℕ}
    {b ready f:MachineState} (obs:RoundObservation p A base k b ready f) (flag:f.indices 114016=2) :
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let perm:=sortedPermutation levels
    let bits:=fun i=>2^orderedLevel levels i
    Antitone bits ∧ ∀ i:Fin p.n,
      let z:=perm i
      let x:=colLength (physicalX p.n b) z
      let w:=rowLength (physicalW p.n b) z
      let a:=(2:ℝ)^NLARootRealDyadicCount.ceiling w
      w≤((2^(bits i):ℕ):ℝ) ∧ a*x≤((2^(bits i):ℕ):ℝ) := by
  intro levels perm bits
  constructor
  · intro i j order
    exact Nat.pow_le_pow_right (by decide) ((ordered_level_antitone levels) order)
  · intro i z x w a
    obtain ⟨_,h1,h2⟩:=both_reference_precisions obs flag z
    let floor:=(2:ℝ)^(20*Nat.clog 2 (2*p.n))
    let gap:=NLASpectralBounds.nearestGap (physicalValues p.n b) z
    have remove (D:ℝ) : D≤floor*(max 1 D*max 1 gap⁻¹):=by
      have q:0≤max 1 D := zero_le_one.trans (le_max_left _ _)
      have r:1≤max 1 gap⁻¹ := le_max_left _ _
      have sh:1≤floor:=one_le_pow₀ (by norm_num)
      calc
        D≤max 1 D:=le_max_right _ _
        _≤max 1 D*max 1 gap⁻¹:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left r q
        _≤_:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right sh (mul_nonneg q (zero_le_one.trans r))
    have b1: w≤(2:ℝ)^bits i:=(remove w).trans h1
    have b2: a*x≤(2:ℝ)^bits i:=(remove (a*x)).trans h2
    exact ⟨by exact_mod_cast b1,by exact_mod_cast b2⟩

end NLARootBatch.ReferenceTransport
end
