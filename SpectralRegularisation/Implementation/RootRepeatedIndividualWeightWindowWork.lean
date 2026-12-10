module

public import SpectralRegularisation.Implementation.RootReselectInstalledWork
public import SpectralRegularisation.Implementation.RootFirstIndividualGainWindowWork

@[expose] public section

/-! The squared-score argument in RootFirstIndividualGainWindowWork is applied
here to the independently recomputed score on the corrected reference. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator

theorem repeated_weight_window {p : Parameters} {A : CMatrix p.n} {dir b r f : MachineState} {z : ℂ}
    (h : SelectedAgain p A dir z b r f) (i : Fin p.n) (hw : 0<weight r i) :
    (2:ℝ)^weight r i ≤ p.radius*‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖ /
      ((2:ℝ)^16*(p.n:ℝ)*NLASpectralBounds.nearestGap (physicalValues p.n b) i) := by
  have act : active r i := by
    by_contra no
    exact (Nat.ne_of_gt hw) (NLAIndividualReferenceSelectorWeightMath.inactive_weight r i no)
  have cap:=(NLAIndividualReferenceSelectorWeightMath.active_weight_spec r (p.order.trans_eq h.dimension.symm)
    i (lt_of_lt_of_eq i.isLt h.dimension.symm) act).2.1
  rw [ratioSq,h.radius,h.dimension,h.scores i] at cap
  let gap:=NLASpectralBounds.nearestGap (physicalValues p.n b) i
  let P:=‖basisProjector (physicalX p.n b) (physicalW p.n b) i‖
  have hg : 0<gap:=(NLASpectralBounds.nearestGap_positive_attained_minimum _ h.installed.1.injective i
    (NLASpectralBounds.fin_has_other_index p.order i)).1
  have hP : 0≤P:=norm_nonneg _
  have hn0 : 0<(p.n:ℝ):=by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) p.order)
  have hr:=p.radius_positive
  let w:=weight r i.val
  have eq4 : (4:ℝ)^w=((2:ℝ)^w)^2 := by rw [←pow_mul,Nat.mul_comm,pow_mul];norm_num
  have eqR : p.radius^2*(P/gap)^2/((2:ℝ)^32*(p.n:ℝ)^2) =
      (p.radius*P/((2:ℝ)^16*(p.n:ℝ)*gap))^2 := by ring
  change (4:ℝ)^w ≤ p.radius^2*(P/gap)^2/((2:ℝ)^32*(p.n:ℝ)^2) at cap
  rw [eq4,eqR] at cap
  exact (sq_le_sq₀ (by positivity) (show 0≤p.radius*P/((2:ℝ)^16*(p.n:ℝ)*gap) by positivity)).mp cap
end NLARootIndividualReference
end
