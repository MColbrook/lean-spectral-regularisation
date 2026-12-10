module

public import SpectralRegularisation.Implementation.RootBatchMarkedTargetNodeGeometryWork
public import SpectralRegularisation.Implementation.RootBatchCorrectedInverseGapWork
public import SpectralRegularisation.Implementation.RootBatchFreshRootsAndOriginalMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Pack
open DeterministicSpectralRegularisation NLAResolventTrueVectors NLARootLocalStagePotential
open scoped Matrix.Norms.L2Operator
theorem growing_query_geometry {p:Parameters}{r l:ℕ}(D:SourceData p.n r l)(z:Fin p.n→ℂ)
    (fine:∀ i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)):
    (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ Function.Injective z ∧ (∀ i j,z i≠D.eigenvals j) ∧
      (‖D.B‖≤3/2 → ∀ i,‖z i‖≤2):=by
  have pos:0<D.H:=by linarith [D.H_large]
  have small:D.H⁻¹≤1:=inv_le_one_of_one_le₀ (by linarith [D.H_large])
  have slow:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n):=by
    intro i
    exact (fine i).trans ((mul_le_of_le_one_left (pow_nonneg (inv_pos.mpr pos).le _) (NLARootAdoptionGeometryBridge.eta_le_one p)).trans
      (pow_le_pow_of_le_one (inv_pos.mpr pos).le small (by omega)))
  exact ⟨slow,NLARootBatch.corrected_labels_injective D z (eta p) (NLARootAdoptionGeometryBridge.eta_le_one p) fine,
    NLARootOldPoleMatchedSource.matched_queries_away D z slow,fun b=>(NLARootBatch.Packed.matched_selected_node_geometry D z slow b).1⟩
end NLARootBatch.Log.Pack
end
