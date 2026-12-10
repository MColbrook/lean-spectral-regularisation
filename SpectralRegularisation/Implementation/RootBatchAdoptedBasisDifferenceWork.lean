module

public import SpectralRegularisation
public import SpectralRegularisation.Implementation.RootBatchBasisPerturbationWork

@[expose] public section

/-! Specialize the checked Euclidean inverse perturbation to the actual scaled
cofactor basis and its physical inverse. The source Frobenius estimate and
the true-dual bound come from SourceDiagonalisationAccuracyWork. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLASourceDiagonalisationAccuracy
open scoped Matrix.Norms.L2Operator

theorem adopted_basis_error {n r s : ℕ} {D : SourceData n r s} {z : Fin n→ℂ} (C : Choices D z)
    (η : ℝ) (hp : 0≤η) (ho : η≤1) (fine : ∀ i,‖z i-D.μ i‖≤η*D.H⁻¹^(100*n))
    (W : CMatrix n) (inv : W*candidateBasis C=1) (op : ‖W‖≤2*D.H^(32*n)) :
    ‖candidateBasis C-trueBasis C‖≤1/100 ∧ ‖W-trueDual C‖≤1/50 := by
  have pos : 0<D.H:=by linarith [D.H_large]
  let δ:=η*D.H⁻¹^(100*n)
  have fine' (i : Fin n) : ‖z i-D.μ i‖≤D.H⁻¹^(60*n):=(fine i).trans (source_radius_100_le_60 D η hp ho)
  have small : ‖candidateBasis C-trueBasis C‖≤D.H^(18*n)*δ:=
    (operatorNorm_le_frobeniusSqrt _).trans (source_basis_frobenius_error C δ (by dsimp [δ];positivity) fine' fine)
  exact BasisPerturbation.adopted_errors D.dimension D.H η D.H_large hp ho (candidateBasis C) (trueBasis C)
    W (trueDual C) inv (true_dual_inverse C fine').2 small op (true_dual_norm_bound C fine')

end NLARootBatch
end
