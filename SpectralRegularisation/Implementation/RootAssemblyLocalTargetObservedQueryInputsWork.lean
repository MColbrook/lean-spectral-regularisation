module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGenuineOriginalInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLowSuffixWork
public import SpectralRegularisation.Implementation.RootBatchMarkedTargetNodeGeometryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAResolventTrueVectors NLARootGeneralCandidate
 NLARootBatch.Packed NLARootBatch.Gather NLALocalIterationMixedMomentContraction NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.OccupiedGroups
 NLARootBatch.MomentConstruction NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
theorem observed_query_inputs {p:Parameters}{r l k j τ:ℕ}{A base:CMatrix p.n}{ref ready chosen origin bank:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(values:D.eigenvals=physicalValues p.n ref)
    (near:∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))(radB:‖D.B‖≤3/2)(side:Bool):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let d:=highCount (orderedLevel lv) τ
    let N:=p.n-d
    let x:=fun i:Fin N=>sourcePole side D (sortedPermutation lv (lowSortedIndex d i))
    let b:=lowSlotBase side
    let U:=rawMatrix bank.memory (bank.indices (b+1)) N k
    let C:=rawMatrix bank.memory (bank.indices (b+4)) k p.n
    LowStoredAt D lv side d z pick k origin bank → bank.indices 180000=p.n →
    bank.indices 113707+2*p.n≤bank.indices 31 → (∀i:Fin p.n,NLAPolynomialDegree.readComplex bank.memory (bank.indices 113707) i.val=z i) →
    AllTargetSource side x U (fun t c=>C c t) z (bank.indices 31) bank ∧
    (∀t,‖z t‖≤2) ∧ (∀i,‖x i‖≤2) ∧ (∀i j:Fin N,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖) ∧
    ∀t i,(if side then star (z t) else z t)≠x i:=by
  intro lv d N x b U C low dim span nodes
  obtain ⟨source,_,_,_,_⟩:=original_target_source low dim span nodes
  obtain ⟨_,disk,sep⟩:=observed_low_suffix_geometry obs flag D values side τ
  obtain ⟨target,avoid⟩:=matched_selected_node_geometry D z near radB
  refine ⟨⟨source.dim,source.rank,source.nspan,source.pspan,source.uspan,source.hspan,source.nodes,source.poles,source.rows,fun _ _=>rfl⟩,target,disk,sep,?_⟩
  intro t i
  cases side
  · exact avoid t (sortedPermutation lv (lowSortedIndex d i))
  · exact fun h=>avoid t (sortedPermutation lv (lowSortedIndex d i)) (star_injective h)
end NLARootBatch.LocalTarget
end
