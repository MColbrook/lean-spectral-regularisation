module

public import SpectralRegularisation.Implementation.RootBatchReferenceRankZeroStaticReadsWork
public import SpectralRegularisation.Implementation.RootBatchReferencePricedStoppedSpatialSetupWork
public import SpectralRegularisation.Implementation.RootPhaseParametersMathWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 65000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ
 NLARootBatch.ExactHead NLARootBatch.TriangularPreparation NLARootBatch.Gather NLARootBatch.MomentGeometry NLARootBatch.LocalTarget NLARootMixedQR
 NLARootBatch.ActualTrial NLARootBatch.Proxy NLARootBatch.Packed NLARootTerminalContinuation NLARootTerminalCompact
open scoped Matrix.Norms.L2Operator

theorem original_stopped_rank_entry {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2)(compact:s.indices 31=compactEnd p.n)
    (mode:s.indices 107700=paperM p.n p.depth)(limit:s.indices 107710=paperK p.n) :
    ∃ (b:ObservedBatch p A base j s) (t:ℕ) (f:MachineState),
      execute (startStaticRank (protectedStoppedSpatialPair sch originalRankSpatialPorts)) t {s with pc:=0}=some f ∧
      Halted (startStaticRank (protectedStoppedSpatialPair sch originalRankSpatialPorts)) f ∧
      b.Entry 0 f ∧ Function.Injective b.original.eigenvals ∧ b.cut*spatialCutoff p.n≤322*p.n*p.L ∧
      Nat.clog 2 (b.anchor+1)≤(Nat.clog 2 (2*(2200+3*w*q^2)+851301)+3)*(p.L+1) ∧
      t≤stoppedSetupCoefficient q w*p.n^2*(spatialCutoff p.n+14)*(p.L+1) := by
  obtain ⟨t,v,u,h,c,G,a,ready,sel,raw,orig,out,entry,D,Q,R,U,V,dig,_,_,signed,hs,_,_,_,_,_,obs,flagged,dx,dw,dv,data,
    qr,ql,_,_,_,_,_,_,right,left,_,floorRoom,prefixMemory,_,_,_,_,guard,placement,belowCache,
    run,done,modeAt,capAt,tail,anchor,top,mem,ix,re,resident,integers,spatial,_⟩ :=
    start_rank_after_measured_geometry sch hq cp flag
  obtain ⟨_,matrix,close,gain,ledger,log,baseRange,head,signs,directory,penalty,mesh,digRange,digAcc,sG,
    beforeRaw,toOrig,_,_,_,_,delta,radius,_,mass,_,⟨groups,entries,fac⟩,descLow,originalsLow⟩:=data
  let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
  let d:=highCount (orderedLevel lv) (spatialCutoff p.n)
  let k:=p.n-d
  let T:=spatialCutoff p.n+14
  let floor:=orig.indices 31+2*directoryWordCount T k
  let b:ObservedBatch p A base j s:= {
    ref:=a, ready:=ready, selected:=sel, observation:=obs, flagged:=flagged, original:=D,
    X:=dx,W:=dw,eigenvalues:=dv,startClose:=close,startDiscriminant:=gain,Q:=Q,R:=R,U:=U,V:=V,
    qr:=by intro side;cases side;exact qr;exact ql
    groupWords:=groups,matrixWords:=entries,floor:=fun _=>floor,digits:=dig,digitBounds:=digRange,
    digitError:=digAcc,logBase:=G,anchor:=entry.indices 31 }
  have fields:=rank_zero_source_fields guard ix re
  have I(i:ℕ)(hi:i∈rankZeroSourceFields):entry.indices i=orig.indices i:=(fields i hi).1
  have L(i:ℕ)(hi:i∈rankZeroSourceFields):entry.registers i=orig.registers i:=(fields i hi).2
  have read:∀i,i<orig.indices 31 → entry.memory i=orig.memory i:=fun i hi=>(congrFun mem i).trans (prefixMemory i hi)
  have oldRoom:orig.indices 31≤entry.indices 31:=by rw [top];exact Nat.le_trans (Nat.le_add_right _ _) floorRoom
  have Gtop:G≤orig.indices 31:=by have last:=log.logLive;unfold recordBase at last;omega
  obtain ⟨baseline,_,baseEnd,_,proxyEnd,proxy,late⟩:=signed_operands_on_halted_run sch hq cp flag signed hs head.source sG
  have dense:=signed_dense_r_intervals sch hq cp flag signed hs log
  obtain ⟨fc,hd,dr,sc,pn,bl⟩:=rank_zero_static_arrays fac head directory signs penalty baseline baseEnd Gtop oldRoom read fields
  have gd(side:Bool):entry.indices (gramDirectoryPort side)=orig.indices 31+(if side then directoryWordCount T k else 0):=by
    cases side
    · change entry.indices 190520 = orig.indices 31+0
      rw [Nat.add_zero]
      exact (ix 190520 (by decide) (by decide) (by decide)).trans right
    · exact (ix 190523 (by decide) (by decide) (by decide)).trans left
  have mptr(side:Bool):entry.indices (mantissaPort side)=out.indices (mantissaPort side):=by
    cases side <;>exact ix _ (by decide) (by decide) (by decide)
  have slot:entry.indices 183049=out.indices 183049:=ix _ (by decide) (by decide) (by decide)
  have library:b.Libraries entry:=by
    change RankLibraries (p:=p) D (physicalX p.n a) (physicalW p.n a) Q R U V (physicalValues p.n a)
      lv d (spatialCutoff p.n) G (recordBase p.n G (paperK p.n+1)+4*(p.n*p.n))
      groups entries (fun _=>floor) dig entry
    rw [←dx,←dw,←dv,←limit]
    refine ⟨fc,hd,dr,sc,pn,?_,?_,?_,?_,?_,spatial,?_,integers,?_,bl,?_,?_⟩
    · rw [I 120002 (by decide),I 120003 (by decide),I 120004 (by decide),log.original]
      exact ⟨baseRange.right,baseRange.left,baseRange.nodes⟩
    · rw [I 114003 (by decide),I 114352 (by decide),I 180013 (by decide),I 183040 (by decide)]
      exact ⟨originalsLow _ (by decide),originalsLow _ (by decide),originalsLow _ (by decide),descLow⟩
    · intro side;rw [I _ (by cases side <;> decide),I 183040 (by decide)];exact dense side
    · intro side;rw [I 183049 (by decide),I _ (by cases side <;> decide)];exact (late side).1
    · intro side;rw [I 183049 (by decide),I _ (by cases side <;> decide),I _ (by cases side <;> decide)]
      exact (late side).2
    · intro side;rw [gd];exact resident side
    · intro side;rw [gd,slot,mptr];exact ⟨belowCache.trans (Nat.le_add_right _ _),belowCache.trans (Nat.le_add_right _ _),placement side⟩
    · rw [I 120001 (by decide)];exact baseEnd
    · rw [I 118000 (by decide)];simpa only [Nat.mul_assoc] using proxyEnd
  have keptLog:∀i∈growingReferencePorts,i∈rankZeroSourceFields:=by decide +kernel
  have book':LoggedReference p 0 G (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) entry:=by
    rw [←dx,←dw,←dv];exact log.progress oldRoom read (fun i hi=>I i (keptLog i hi))
  have bases':BasesBeforeLog p.n G entry:=by
    refine ⟨?_,?_,?_⟩
    · rw [I 120002 (by decide)];exact baseRange.right
    · rw [I 120003 (by decide)];exact baseRange.left
    · rw [I 131141 (by decide)];exact baseRange.nodes
  have state:b.point 0 entry=b.startPoint:=by
    change (⟨logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 G entry.memory,
      proxyMatrix (physicalE p.n s) (recordBase p.n G 1) 0 entry.memory⟩:Point p.n)=⟨D.B,physicalE p.n s⟩
    rw [←dx,←dw,←dv, log_matrix_before _ _ _ log.logLive read,←matrix]
    simp [proxyMatrix]
  have proxy':physicalE p.n entry=physicalE p.n s:=by
    rw [←proxy];unfold physicalE;rw [I 118000 (by decide)]
    exact NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ read (by simpa [Nat.mul_assoc] using proxyEnd.trans Gtop)
  have oDim:out.indices 130800=p.n:=(guard _ (by decide)).1.trans log.dim
  have oBase:out.indices 131202=G:=(guard _ (by decide)).1.trans log.records
  have first:entry.indices 130801=recordBase p.n G 1:=by rw [tail,oDim,oBase]
  have entry0:b.Entry 0 entry:= by
    refine ⟨library,book',bases',?_,proxy',first,(L _ (by decide)).trans radius,
      (L _ (by decide)).trans delta,(L _ (by decide)).trans mesh,modeAt.trans mode,capAt.trans limit,rfl,anchor.trans top.symm⟩
    rw [state]
    change AcceptedLedger p ⟨D.B,physicalE p.n s⟩ ⟨D.B,physicalE p.n s⟩ 0 (physicalValues p.n a)
    rw [←dv];exact ledger
  have n1:1≤p.n:=by have:=p.order;omega
  have rank:s.indices 107710≤p.n:=limit.le.trans (NLARootPhaseParameters.phaseK_upper _ n1)
  obtain ⟨t',f',ex,halt,_,addr,price⟩:=price_stopped_spatial_setup sch hq cp flag compact rank
  obtain ⟨ct,cf⟩:=execute_halted_trace_unique _ _ _ _ _ _ run ex done halt
  subst f'
  refine ⟨b,_,entry,run,done,entry0,?_,mass,addr,ct.le.trans price⟩
  change Function.Injective D.eigenvals
  rw [dv];exact obs.injective
end NLARootBatch.ReferenceStarter
end
