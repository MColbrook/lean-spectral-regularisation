module

public import SpectralRegularisation.Implementation.RootRepeatedPoleEnvelopeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLAIndividualAllocatedDirectionsExecution NLAIndividualMatrixVector NLAIndividualCoordinateAdjustment
open scoped Matrix.Norms.L2Operator BigOperators

theorem repeated_basis_caps (p : Parameters) (X W : CMatrix p.n) (x : ‖X‖≤(p.n:ℝ))
    (w : ‖W‖≤(p.n:ℝ)*(2*((2:ℝ)^(oldGapExponent p))^(2*p.n))) :
    let M:=(2:ℝ)^repeatedBasisBits p.n p.L (oldGapExponent p)
    ‖X‖≤M ∧ ‖W‖≤M :=by
  intro M
  have dim:=NLARootSeedTriangularSubstitutionDyadic.cover_dimension p.n p.L p.delta p.delta_positive
    (by linarith only [p.delta_half]) p.level_cover
  constructor
  · exact x.trans (dim.trans (pow_le_pow_right₀ (by norm_num) (by unfold repeatedBasisBits;omega)))
  · apply w.trans
    dsimp only [M,repeatedBasisBits]
    calc
      _≤((2:ℝ)^p.L)*(2*((2:ℝ)^(oldGapExponent p))^(2*p.n)):=mul_le_mul_of_nonneg_right dim (by positivity)
      _=(2:ℝ)^(p.L+1+oldGapExponent p*(2*p.n)):=by
        rw [pow_add (2:ℝ) (p.L+1),pow_add (2:ℝ) p.L,pow_one,pow_mul (2:ℝ) (oldGapExponent p) (2*p.n),mul_assoc]
    
end NLARootIndividualReference
end
