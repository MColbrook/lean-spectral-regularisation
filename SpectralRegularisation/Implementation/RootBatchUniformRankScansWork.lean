module

public import SpectralRegularisation.Implementation.RootBatchReferenceTauRealBoundWork
public import SpectralRegularisation.Implementation.RootBatchPricedRankMomentCountWork
public import SpectralRegularisation.Implementation.RootBatchAllRankBillScalarWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 85000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy
open NLARootBatch.RankStorage
open NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootMixedQR NLALocalIterationMixedMomentExecutionData NLARootBatch.MomentEmbed
open NLARootBatch.ActualTrial NLARootBatch.Log.Correction NLARootBatch.Packed NLARootBatch.Proxy
open NLARootPhaseParameters NLARootBatch.CandidateRootClock NLAFFTClientBatchedCoreArbitraryLogScale
def strictCountConstant:ℕ:=18*localTargetPhaseConstant+10100+7*fullMeasurePorts.length
theorem uniform_rank_scans :
    ∃q w:ℕ,∃sch:NLAFixedRankMatrix.Scheme q w,∃H:ℝ, 2≤q ∧ 0<H ∧
    ∀(F c:ℕ){p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{initial a:MachineState}
        (b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p),
      b.cut*spatialCutoff p.n≤322*p.n*p.L →
      b.anchor+1500*(p.n+1)^3≤F*(p.n+1)^3*p.L^8 →
      Nat.clog 2 (b.anchor+1)≤c*(p.L+1) →
      b.Entry k a → a.pc=0 → k≤paperK p.n →
      ∃u v,execute (originalCountedRank sch) u a=some v ∧ Halted (originalCountedRank sch) v ∧ Nonempty (b.Scored k v) ∧
        Nat.clog 2 (v.indices 31+1)≤(c+82)*(p.L+1) ∧
        (u:ℝ)≤measuredRankCoefficient F c H strictCountConstant*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11:=by
  obtain ⟨q,w,sch,H,hq,hH,pay⟩:=uniform_all_node_head_pair_clock
  refine ⟨q,w,sch,H,hq,hH,?_⟩
  intro F c p A base j k initial a b cp fast cut anchor digits en pc limit
  have n1:1≤p.n:=by have:=p.order;omega
  have τ:=spatial_cutoff_real p.n n1
  have hs:=ObservedBatch.priced_current_source sch hq b cp fast en pc limit F anchor H τ.2.le
    (fun r l hr hl ptr lowR lowL=>pay p.n p.L (spatialCutoff p.n) r l b.cut hr hl ptr n1 p.level_positive
      (lowR.trans (Nat.add_le_add_right limit 1)) (lowL.trans (Nat.add_le_add_right limit 1)) cut τ.1)
  obtain ⟨u,v,ex,hv,state,heap,fee⟩:=ObservedBatch.priced_current_moment_count sch hq b cp fast en pc limit c
     (level_floors p).2.1 digits (rankSourceFee p F H) hs τ.2.le
  exact ⟨u,v,ex,hv,state,heap,fee.trans (measured_rank_scalar_bill p F c H hH.le strictCountConstant)⟩
end NLARootBatch.ReferenceStarter
end
