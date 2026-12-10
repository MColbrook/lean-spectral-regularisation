module

public import SpectralRegularisation.Implementation.RootBatchReferenceActualDualScalesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferencePrecision
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootRecurrentSelector NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator BigOperators

/-- Simultaneous accuracy for the stored right basis and the separately
dyadically normalized adjoint-left basis, with their common physical gap. -/
theorem both_reference_precisions {p : Parameters} {A base : CMatrix p.n} {k : ℕ}
    {b ready f : MachineState} (obs : RoundObservation p A base k b ready f)
    (flag : f.indices 114016=2) (i : Fin p.n) :
    let x := colLength (physicalX p.n b) i
    let w := rowLength (physicalW p.n b) i
    let a := (2:ℝ)^NLARootRealDyadicCount.ceiling w
    let g := NLASpectralBounds.nearestGap (physicalValues p.n b) i
    let bound := (2:ℝ)^recordBits p.L (weight ready i)
    let floor := (2:ℝ)^(20*Nat.clog 2 (2*p.n))
    ((1/2:ℝ) ≤ x ∧ x≤1 ∧ (1/2:ℝ)≤w/a ∧ w/a≤1) ∧
    floor*(max 1 w*max 1 g⁻¹)≤bound ∧ floor*(max 1 (a*x)*max 1 g⁻¹)≤bound := by
  intro x w a g bound floor
  obtain ⟨xlo,xhi,wlo,whi,rc,lc⟩:=actual_dual_scales obs i
  have h := (observed_batch_precision obs flag).2.2 i
  have nonnegative : 0≤max 1 g⁻¹ := zero_le_one.trans (le_max_left _ _)
  have factor : 0≤floor := by dsimp [floor]; positivity
  have mono (D : ℝ) (dc : D≤2*‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖) :
      floor*(max 1 D*max 1 g⁻¹)≤bound :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (max_le_max_left 1 dc) nonnegative) factor).trans h
  exact ⟨⟨xlo,xhi,wlo,whi⟩,mono w rc,mono (a*x) lc⟩

end NLARootBatch.ReferencePrecision
end
