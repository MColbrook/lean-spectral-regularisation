module

public import SpectralRegularisation.Implementation.RootBatchTrueCountPhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankAtlasBaseLogWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWholePhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchActualFullCountAddressDigitsWork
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
open NLARootPhaseParameters
def momentAndCountFee (p:Parameters)(c:ℕ):ℝ:=
  (wholeMeasuredPhaseConstant (c+11):ℝ)*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^3+
  ((18*localTargetPhaseConstant+10100+7*fullMeasurePorts.length:ℕ):ℝ)*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^2+
  (7*savedMomentPorts.length+2:ℕ)
namespace ObservedBatch
theorem priced_current_moment_count {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){p:Parameters}{A base:CMatrix p.n}{j k:ℕ}
    {initial s:MachineState}(b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (entry:b.Entry k s)(pc:s.pc=0)(limit:k≤paperK p.n)(c₀:ℕ)(logN:Nat.clog 2 (2*p.n)≤p.L)
    (anchorLog:Nat.clog 2 (b.anchor+1)≤c₀*(p.L+1))(sourceFee:ℝ)
    (sourceRun:∃u v,execute (boundedRankSource sch) u s=some v ∧ Halted (boundedRankSource sch) v ∧ (u:ℝ)≤sourceFee)
    (tauUpper:(spatialCutoff p.n:ℝ)≤2*(p.n:ℝ)^(23/192:ℝ)):
    ∃ t f,execute (originalCountedRank sch) t s=some f ∧ Halted (originalCountedRank sch) f ∧ Nonempty (b.Scored k f) ∧ Nat.clog 2 (f.indices 31+1)≤(c₀+82)*(p.L+1) ∧ (t:ℝ)≤sourceFee+momentAndCountFee p c₀ :=by
  obtain ⟨norm,disc,_,_,rank,time⟩:=entry.ledger.query_window cp fast limit rfl b.startClose b.startDiscriminant
  have refs:=entry.libraries
  have startL:b.logBase≤b.staging:=by unfold staging recordBase;omega
  have height:=high_count_le (orderedLevel b.levels) (spatialCutoff p.n)
  have eg:b.original.eigenvals=physicalValues p.n b.ref:=b.eigenvalues
  have rad:0<s.registers 106180:=by rw [entry.radius];exact p.radius_positive
  obtain ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,sourceGo,sourceHalt,pu,pv,ad,ph,pt,bc,front,cap,rpos,rk,lpos,lk,db,dx,dw,dv,dh,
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
  have hlr(side:Bool):ranks side≤p.n:=((caps side).trans (min_le_left _ _)).trans (Nat.sub_le _ _)
  have size0:f.indices 31≤b.anchor+1500*(p.n+1)^3:=by simpa only [entry.frontier] using cap
  have digits:=actual_counted_workspace_digits p.n (p.n-b.cut) (max (ranks false) (ranks true)) p.L c₀
    (f.indices 31) (g.indices 31) (final.indices 31) b.anchor (Nat.sub_le _ _) (max_le (hlr false) (hlr true)) logN anchorLog size0 space frontQ
  have capK (side:Bool):ranks side≤k+1:=by
    have small:=(caps side).trans (min_le_right _ _)
    cases side <;> first | exact small.trans rk | exact small.trans lk
  have K:max (ranks false) (ranks true)≤phaseK p.n+1:=
    (max_le (capK false) (capK true)).trans (Nat.add_le_add_right limit 1)
  have nn:1≤p.n:=by omega
  have heap₀:=compact_low_base_log nn logN size0 (show f.indices 31≤f.indices 31+400*(p.n+1)^2 by omega)
  have heap:Nat.clog 2 (f.indices 31+1)≤(c₀+11)*(p.L+1):=by
    nlinarith only [heap₀,anchorLog,Nat.zero_le p.L]
  have payM:=whole_measured_phase_clock p.n (p.n-b.cut) (ranks false) (ranks true) p.L k (f.indices 31) (c₀+11)
    nn (Nat.sub_le _ _) (max_le (hlr false) (hlr true)) K limit logN heap tauUpper
  have paidM:=((Nat.cast_le (α:=ℝ)).mpr rate).trans payM
  have paidC:=whole_count_after_moments p.n p.L (spatialCutoff p.n) (max (ranks false) (ranks true)) fullMeasurePorts.length count nn logN K tauUpper bill
  obtain ⟨t₀,v₀,run₀,halt₀,price₀⟩:=sourceRun
  have eq:=execute_halted_trace_unique _ _ _ _ _ _ sourceGo run₀ sourceHalt halt₀
  have paidS:=eq.1.symm ▸ price₀
  exact ⟨_,final,ce,ch,⟨⟨s,entry,r,l,D,⟨rpos,rk⟩,⟨lpos,lk⟩,dx,dw,dv,dh,db,z,pick,inj,near,cl,out,sources,tail,g,_,src,
    (fun x hx=>(old x (hx.trans_le oldOut)).trans (words x hx)),oldOut.trans grow,dir,exit,log,bases,pencil,static,oldtop.trans (oldOut.trans grow),
    gs,gp,proxy,pr,score,tc,frozen,ctrl,frontQ,er,br,pr0⟩⟩,digits,by
    dsimp only [momentAndCountFee]
    push_cast at paidS paidC ⊢
    linarith only [paidM,paidC,paidS]⟩
end ObservedBatch
end NLARootBatch.ReferenceStarter
end
