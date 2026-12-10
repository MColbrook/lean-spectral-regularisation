module

public import SpectralRegularisation.Implementation.RootBatchExactHeadFromReferenceTablesWork
public import SpectralRegularisation.Implementation.RootBatchMarkedTargetNodeGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.ExactHead
open NLARootBatch.PrecisionGroups Matrix DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors NLARootBatch.Gather NLARootBatch.ReferenceTransport
  NLARootBatch.ReferencePrecision NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector
open scoped Matrix.Norms.L2Operator
theorem observed_head_geometry {p:Parameters} {r l j:ℕ} {old seed:CMatrix p.n} {a ready chosen:MachineState}
    (obs:RoundObservation p old seed j a ready chosen) (D:SourceData p.n r l) (z:Fin p.n→ℂ) (left:Bool)
    (values:D.eigenvals=physicalValues p.n a) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (rad:‖D.B‖≤3/2)
    (inj:Function.Injective z):
    let levels:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let poles:=sortedPoles D levels left
    let targets:=orientedNodes left z
    Function.Injective poles ∧ Function.Injective targets ∧ ∀ i j,targets i≠poles j:=by
  intro levels poles targets
  have h:Function.Injective D.eigenvals:=values.symm ▸ obs.injective
  obtain ⟨_,away⟩:=NLARootBatch.Packed.matched_selected_node_geometry D z near rad
  have sorted:Function.Injective (fun i=>D.eigenvals (sortedPermutation levels i)):=h.comp (sortedPermutation levels).injective
  cases left
  · exact ⟨sorted,inj,fun i j=>away i (sortedPermutation levels j)⟩
  · refine ⟨?_,?_,?_⟩
    · intro i j eq;apply sorted;apply star_injective;exact eq
    · intro i j eq;apply inj;apply star_injective;exact eq
    · intro i j eq;apply away i (sortedPermutation levels j);apply star_injective;exact eq
end NLARootBatch.ExactHead
end
