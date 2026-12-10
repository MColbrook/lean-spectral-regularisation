module

public import SpectralRegularisation.Implementation.RootBatchOriginalRankSourceForCompleteAtlasWork
public import SpectralRegularisation.Implementation.RootBatchOriginalRankSourceForSpatialAtlasWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryLedgerWork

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
theorem initial_rank_data_with_geometry_header {qm wm:ℕ}(sch:NLAFixedRankMatrix.Scheme qm wm)(hq:2≤qm)
    {p:Parameters}{A base:CMatrix p.n}{j G K d:ℕ}{initial ref ready sel s:MachineState}
    (cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)
    (Ds:SourceData p.n 1 1)(dx:Ds.X₀=physicalX p.n ref)(dw:Ds.W₀=physicalW p.n ref)(dl:Ds.eigenvals=physicalValues p.n ref)
    (startEq:Ds.B=logMatrix Ds.X₀ Ds.W₀ Ds.eigenvals 0 G s.memory)
    (first:frob (Ds.B-physicalB p.n initial)≤eta p)(retained:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n initial).charpoly.discr‖≤‖Ds.B.charpoly.discr‖)
    (ledger:AcceptedLedger p ⟨Ds.B,physicalE p.n initial⟩ ⟨Ds.B,physicalE p.n initial⟩ 0 Ds.eigenvals)
    (book:LoggedReference p 0 G Ds.X₀ Ds.W₀ Ds.eigenvals s)(bases:BasesBeforeLog p.n G s)(limit:s.indices 107710=K)
    (ds:d≤p.n)(Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let levels:=orderedLevel lv
    let start:=recordBase p.n G (K+1)
    let finish:=start+4*(p.n*p.n)
    CachedReferenceFactors lv Ds.X₀ Ds.W₀ s Q R U V q raw →
    ReferenceHeadView lv Ds.X₀ Ds.W₀ Ds.eigenvals (fun side=>if side then V else R) d (s.indices 180013) s →
    SignGroupDirectory levels s → finish≤s.indices 114003 → finish≤s.indices 114352 → finish≤s.indices 180013 → finish≤s.indices 183040 →
    finish≤s.indices 178241 → finish≤s.indices 178111 → s.indices 178241+2*(p.n*p.n)≤s.indices 183040 →
    s.indices 178111+2*(p.n*p.n)≤s.indices 183040 →
    ∃ (u v h t r l hr hl addr:ℕ) (out f ent:MachineState) (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z)
      (live:recordBase p.n G (0+1)≤out.indices 31),
      let arena:=arenaOf _ _ _ _ live
      execute (sourcesForCompleteAtlas sch) (u+1+v+1+(h+1+t)+7*sourceAndDirectoryPorts.length) {s with pc:=0}=some f ∧
      Halted (sourcesForCompleteAtlas sch) f ∧
      u≤10000*(p.n+1)*(0+2)^2+15 ∧ v≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(0+2)^2+7*retainedGroupKeys.length ∧
      addr=arena.R+2*p.n*(0+1)+146*(p.n+1) ∧ (h:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {ent with pc:=0} ∧
      t≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 qm wm p.n r d hr+wholeClock 32 qm wm p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      0<r ∧ r≤0+1 ∧ 0<l ∧ l≤0+1 ∧ D.B=Ds.B ∧ D.X₀=Ds.X₀ ∧ D.W₀=Ds.W₀ ∧ D.eigenvals=Ds.eigenvals ∧ D.H=H p ∧
      ReachedGroupSources (p:=p) D finish ready out ∧ (∀side,tailAddress side out+21≤out.indices 183049) ∧
      s.indices 31≤out.indices 31 ∧ out.indices 31≤f.indices 31 ∧ (∀x,x<out.indices 31 → f.memory x=out.memory x) ∧
      CallSource D z f ∧ HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) f ∧
      f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv (fun x=>if x then V else R) ds side i) ∧
      (∀i∈sourceAndDirectoryPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      (∀i∈[180012,180013,183040,183041,183049],f.indices i=out.indices i) ∧
      (∀x,x<s.indices 31 → (x<start ∨ finish≤x) → (x<s.indices 183040 ∨ s.indices 183049≤x) → f.memory x=s.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro lv levels start finish fact head dirs nf sf df af right left re le
  let a:MachineState:={s with pc:=0}
  have grow0:s.indices 31≤a.indices 31:=le_rfl
  have old(x:ℕ)(hx:x<s.indices 31):a.memory x=s.memory x:=rfl
  have b0:LoggedReference p 0 G (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) a:=by
    rw [←dx,←dw,←dl];exact book.progress grow0 old (fun _ _=>rfl)
  have f0:CachedReferenceFactors lv (physicalX p.n ref) (physicalW p.n ref) a Q R U V q raw:=by
    rw [←dx,←dw];exact cached_factors_after_prefix fact (fun _ _=>rfl) grow0 old
  have h0:ReferenceHeadView lv (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) (fun side=>if side then V else R) d (a.indices 180013) a:=by
    rw [←dx,←dw,←dl];exact head.move grow0 old (fun _ _=>rfl)
  have d0:SignGroupDirectory levels a:=dirs.retain rfl rfl grow0 old
  have bb:BasesBeforeLog p.n G a:=⟨bases.right,bases.left,bases.nodes⟩
  have mat:logMatrix (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) 0 G a.memory=Ds.B:=by rw [←dx,←dw,←dl];exact startEq.symm
  have represented:=mat
  unfold logMatrix at represented
  obtain ⟨norm,disc,_,_,rank,fuel⟩:=ledger.query_window cp fast (Nat.zero_le _) rfl first retained
  have floor:=ledger.floor
  have ga:G≤start:=Nat.le_add_right .. 
  have denses(side:Bool):finish≤a.indices (trianglePort side) ∧ a.indices (trianglePort side)+2*(p.n*p.n)≤a.indices 183040:=by
    cases side
    · exact ⟨right,re⟩
    · exact ⟨left,le⟩
  obtain ⟨u,v,h,t,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,hf,c1,c2,ad,c3,c4,rp,rk,lp,lk,db,xx,ww,vv,HH,rest⟩:=
    original_rank_source_for_complete_atlas sch hq obs flag rfl b0 bb rank fuel (Nat.zero_le K) limit ds Q R U V q raw
      (by rw [represented];exact norm) (by rw [represented];exact disc) (fun i=>by rw [represented,←dl];exact floor i)
      f0 h0 d0 (bases.right.trans ga) (bases.left.trans ga) (book.original.symm ▸ bases.nodes.trans ga)
      nf sf df af denses
  exact ⟨u,v,h,t,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,hf,c1,c2,ad,c3,c4,rp,rk,lp,lk,db.trans mat,xx.trans dx.symm,ww.trans dw.symm,vv.trans dl.symm,HH,rest⟩
end NLARootBatch.ReferenceStarter
end
