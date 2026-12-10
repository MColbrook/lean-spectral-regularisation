module

public import SpectralRegularisation.Implementation.RootBatchRankSourceFeeInputsWork
public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredRankBothDecisionsWork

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
open NLARootPhaseParameters NLAFFTClientBatchedCoreArbitraryLogScale NLARootBatch.CandidateRootClock
def rankSourceFee (p:Parameters)(F:ℕ)(head:ℝ):ℝ:=
  600*lowPairPhaseConstant*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^3+
  candidatePhaseCoefficient F*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11+
  head*logSix p.n*(p.L:ℝ)*(p.n:ℝ)^(1+545/576:ℝ)+7*(retainedGroupKeys.length+sourceAndDirectoryPorts.length:ℕ)
namespace ObservedBatch
theorem priced_current_source {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){p:Parameters}{A base:CMatrix p.n}{j k:ℕ}
    {initial s:MachineState}(b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (entry:b.Entry k s)(pc:s.pc=0)(limit:k≤paperK p.n)(F:ℕ)
    (anchor:b.anchor+1500*(p.n+1)^3≤F*(p.n+1)^3*p.L^8)(head:ℝ)
    (upper:(spatialCutoff p.n:ℝ)≤2*(p.n:ℝ)^(23/192:ℝ))
    (headFee:∀r l hr hl ptr:ℕ,r≤k+1 → l≤k+1 →
      ((pairedCofactorClock p.n r l ptr+wholeClock 32 q w p.n r b.cut hr+wholeClock 32 q w p.n l b.cut hl+
        operandBill p.n r b.cut p.L+operandBill p.n l b.cut p.L :ℕ):ℝ)≤
        head*logSix p.n*(p.L:ℝ)*(p.n:ℝ)^(1+545/576:ℝ)):
    ∃ steps f,execute (boundedRankSource sch) steps s=some f ∧ Halted (boundedRankSource sch) f ∧ (steps:ℝ)≤rankSourceFee p F head :=by
  obtain ⟨norm,disc,_,_,rank,time⟩:=entry.ledger.query_window cp fast limit rfl b.startClose b.startDiscriminant
  have refs:=entry.libraries
  have startL:b.logBase≤b.staging:=by unfold staging recordBase;omega
  have height:=high_count_le (orderedLevel b.levels) (spatialCutoff p.n)
  obtain ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,halt,pu,pv,ad,ph,abi,pt,bc,front,cap,_,rk,_,lk,_⟩:=
    bounded_rank_root_fee sch hq b.observation b.flagged pc entry.log entry.bases rank time limit entry.cap height
     b.Q b.R b.U b.V b.groupWords b.matrixWords
     norm disc entry.ledger.floor refs.fact refs.head refs.directory
     (refs.original.1.trans startL) (refs.original.2.1.trans startL) (refs.original.2.2.trans startL)
     refs.boundaries.1 refs.boundaries.2.1 refs.boundaries.2.2.1 refs.boundaries.2.2.2 refs.dense
  have root:=actual_candidate_root_phase_clock p ent (k+1) F (ent.indices 31) (by change k+1≤paperK p.n+1;omega)
    (by have hp:=abi.2.2.2;rw [entry.frontier] at cap;omega) abi.1 abi.2.1 abi.2.2.1 rfl
  have pair: t≤pairedCofactorClock p.n r l addr+wholeClock 32 q w p.n r b.cut hr+wholeClock 32 q w p.n l b.cut hl+
      operandBill p.n r b.cut p.L+operandBill p.n l b.cut p.L:=by
    simpa only [pairedCofactorClock,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using pt
  have hw:= (show (t:ℝ)≤_ from (Nat.cast_le.mpr pair)).trans (headFee _ _ _ _ _ rk lk)
  let arena:=arenaOf _ _ _ _ live
  have fc:=factors_charge arena (show k+1≤p.n from rank)
  have fpay:18+1+(factorsClock arena+11)+3+12≤4096*(p.n+1)*(k+2)+15:=by
    change 18+1+(factorsClock arena+11)≤4096*(p.n+1)*(k+2) at fc
    omega
  have cheap:=overhead_rank_source u v c p.n k r l p.L retainedGroupKeys.length sourceAndDirectoryPorts.length _ rk lk rank pu pv bc fpay
  have low:=low_pair_phase_clock p.n (spatialCutoff p.n) p.L k (by omega) limit upper
  refine ⟨_,f,run,halt,?_⟩
  have castCheap:= (Nat.cast_le (α:=ℝ)).mpr cheap
  push_cast at castCheap low ph ⊢
  dsimp only [rankSourceFee]
  push_cast
  linarith only [castCheap,low,root,hw,ph]
end ObservedBatch
end NLARootBatch.ReferenceStarter
end
