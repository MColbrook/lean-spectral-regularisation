module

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
namespace ObservedBatch
theorem execute_current_count {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){p:Parameters}{A base:CMatrix p.n}{j k:ℕ}
    {initial s:MachineState}(b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (entry:b.Entry k s)(pc:s.pc=0)(limit:k≤paperK p.n):
    ∃ t f,execute (originalCountedRank sch) t s=some f ∧ Halted (originalCountedRank sch) f ∧ Nonempty (b.Scored k f) :=by
  obtain ⟨norm,disc,_,_,rank,time⟩:=entry.ledger.query_window cp fast limit rfl b.startClose b.startDiscriminant
  have refs:=entry.libraries
  have startL:b.logBase≤b.staging:=by unfold staging recordBase;omega
  have height:=high_count_le (orderedLevel b.levels) (spatialCutoff p.n)
  have eg:b.original.eigenvals=physicalValues p.n b.ref:=b.eigenvalues
  have rad:0<s.registers 106180:=by rw [entry.radius];exact p.radius_positive
  obtain ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,_,_,pu,pv,ad,ph,pt,bc,front,cap,rpos,rk,lpos,lk,db,dx,dw,dv,dh,
    sources,tail,oldtop,rawtop,words,call,hm,pSpan,hSpan,pv2,hv,node,mask,hp,ports,outPorts,frame,inj,near,cl,apart,
    measure,g,ranks,go,stop,src,callG,headG,caps,rate,up,space,old,headers,log,bases,exit,pencil,proxy,pr,bm,gs,gp,static,
    count,final,score,ce,ch,bill,frozen,tc,er,br,pr0,frontQ,ctrl⟩ :=
    choose_from_original_logged_rank sch hq b.observation b.flagged pc entry.log entry.bases rank time limit entry.cap height
     b.original b.floor b.Q b.R b.U b.V b.groupWords b.matrixWords
     norm disc entry.ledger.floor refs.fact refs.head refs.directory
     (refs.original.1.trans startL) (refs.original.2.1.trans startL) (refs.original.2.2.trans startL)
     refs.boundaries.1 refs.boundaries.2.1 refs.boundaries.2.2.1 refs.boundaries.2.2.2 refs.dense
     rfl eg rad b.qr refs.spatial refs.grids refs.integers refs.positions entry.first (refs.oldProxy.trans startL)
     entry.radius entry.delta entry.threshold refs.baseline (refs.oldMatrix.trans startL)
  have grow:f.indices 31≤g.indices 31:=up
  have oldOut:out.indices 31≤f.indices 31:=by omega
  have dir (i:ℕ)(hi:i∈[183040,183041,180012]) : g.indices i=out.indices i:=by
    obtain (rfl|rfl|rfl):i=183040∨i=183041∨i=180012:=by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hi
    all_goals exact (headers _ (by decide)).1.trans (outPorts _ (by decide))
  exact ⟨_,final,ce,ch,⟨⟨s,entry,r,l,D,⟨rpos,rk⟩,⟨lpos,lk⟩,dx,dw,dv,dh,db,z,pick,inj,near,cl,out,sources,tail,g,_,src,
    (fun x hx=>(old x (hx.trans_le oldOut)).trans (words x hx)),oldOut.trans grow,dir,exit,log,bases,pencil,static,oldtop.trans (oldOut.trans grow),
    gs,gp,proxy,pr,score,tc,frozen,ctrl,frontQ,er,br,pr0⟩⟩⟩
end ObservedBatch
end NLARootBatch.ReferenceStarter
end
