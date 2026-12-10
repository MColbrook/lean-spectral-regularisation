module

public import SpectralRegularisation.Implementation.RootRepeatedPoleExponentWork
public import SpectralRegularisation.Implementation.RootGeneralCoordinateFloorBitsWork
public import SpectralRegularisation.Implementation.RootSecondIndividualOldValueLowerWork
public import SpectralRegularisation.Implementation.RootRepeatedTrialBootstrapWork
public import SpectralRegularisation.Implementation.RootSecondIndividualTrialGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem repeated_actual_threshold (p : Parameters) (X W : CMatrix p.n) (x : ‖X‖≤(p.n:ℝ))
    (w : ‖W‖≤(p.n:ℝ)*(2*((2:ℝ)^(oldGapExponent p))^(2*p.n))) :
    ((2:ℝ)^repeatedFloorBits p.n p.L (oldGapExponent p))⁻¹≤threshold X W :=by
  have one : 1≤p.n:=by have:=p.order;omega
  have dim:=NLARootSeedTriangularSubstitutionDyadic.cover_dimension p.n p.L p.delta p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  apply NLARootFirstIndividualUpdate.general_threshold_dyadic X W one dim
  · exact x.trans (dim.trans (pow_le_pow_right₀ (by norm_num) (by unfold repeatedBasisBits;omega)))
  · apply w.trans
    unfold repeatedBasisBits
    calc
      _≤((2:ℝ)^p.L)*(2*((2:ℝ)^(oldGapExponent p))^(2*p.n)):=mul_le_mul_of_nonneg_right dim (by positivity)
      _=(2:ℝ)^(p.L+1+oldGapExponent p*(2*p.n)):=by
        rw [pow_add (2:ℝ) (p.L+1),pow_add (2:ℝ) p.L,pow_one,pow_mul (2:ℝ) (oldGapExponent p) (2*p.n),mul_assoc]
    
theorem repeated_pole_envelope (p : Parameters) (th dist : ℝ)
    (floor : ((2:ℝ)^repeatedFloorBits p.n p.L (oldGapExponent p))⁻¹≤th)
    (separation : p.radius*th^2*(((2:ℝ)^oldGapExponent p)⁻¹)^(p.n-1)/(4:ℝ)^(p.n-1)≤dist) :
    dist⁻¹≤H p :=by
  have one : 1≤p.n:=by have:=p.order;omega
  have rad:=NLARootOldPoleRadiusDyadic.radius_lower p.delta p.radius one p.level_positive
    (paperM_bounds p).1 p.delta_positive (by linarith only [p.delta_half]) p.level_cover p.radius_positive
    (by linarith only [radius_small p,p.delta_half]) p.radius_next
  have lo:=NLARootOldPoleReferenceDistance.pole_distance_dyadic p.radius th th ((2:ℝ)^oldGapExponent p)⁻¹ dist
    p.n (42+5*p.L) (repeatedFloorBits p.n p.L (oldGapExponent p)) (oldGapExponent p)
    rad floor floor le_rfl (by simpa only [pow_two,mul_assoc] using separation)
  exact NLARootOldPoleEnvelopeAlgebra.reciprocal_distance_upper _ _ _ lo (repeated_pole_margin _ _ p.order p.level_positive)
end NLARootIndividualReference
end
