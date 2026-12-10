module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetCurrentHeadInputsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMeasuredLowArenaWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLowTargetsAddedBoundWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMomentInputWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceDynamicAtlasClaimWork
public import SpectralRegularisation.Implementation.RootBatchHeadReferenceMemoryWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 35000
set_option maxHeartbeats 3200000
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLAResolventTrueVectors NLARootGeneralCandidate
 NLARootBatch.Packed NLARootBatch.Gather NLARootBatch.ExactHead NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootIndividualReference NLARootLocalStagePotential NLAIndividualReferenceSelector NLARootBatch.OccupiedGroups
 NLARootBatch.MomentConstruction NLARootBatch.MomentEmbed NLAFFTClientCauchyDenseCanonicalData NLAResolventVectorAccuracy
 NLARootMixedQR NLALocalIterationMixedMomentExecutionData NLARootBatch.TriangularPreparation
open scoped Matrix.Norms.L2Operator
theorem current_head_low_space {p:Parameters}{r l j d F G t:ℕ}{A base:CMatrix p.n}{ref ready chosen a f:MachineState}
    (obs:RoundObservation p A base j ref ready chosen)(flag:chosen.indices 114016=2)
    (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(W:D.W₀=physicalW p.n ref)
    (R:Bool→CMatrix p.n)(pc:a.pc=0)(hd:d≤p.n)(rmax:r≤p.n)(lmax:l≤p.n)
    (head:HeadMemory D z pick (fun i:Fin p.n=>recordLevel p.L (weight ready i)) R d F G a)
    (ex:execute measuredLowWithGeometry t a=some f)(halt:Halted measuredLowWithGeometry f):
    f.indices 31≤a.indices 31+400*(p.n+1)^2:=by
  obtain ⟨v,g,_,_,go,hg,_,size,_,_,_,_⟩:=compute_low_with_geometry_space obs flag D W z pick a pc
    head.dim head.cut hd head.numer head.bound head.raw head.source
  have eq:f=g:=(execute_halted_trace_unique _ _ _ _ _ _ ex go halt hg).2
  rw [eq]
  have u:=low_targets_added_bound p.n d r rmax
  have w:=low_targets_added_bound p.n d l lmax
  omega
end NLARootBatch.LocalTarget
end
