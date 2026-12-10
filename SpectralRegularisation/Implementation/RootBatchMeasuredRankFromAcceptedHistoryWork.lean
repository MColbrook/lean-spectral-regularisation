module

public import SpectralRegularisation.Implementation.RootBatchBoundedRankSourceFromHistoryWork
public import SpectralRegularisation.Implementation.RootBatchPricedProtectedOriginalMomentsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceBoundedRankSpatialBooksWork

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
def originalMeasuredRank {qm wm : ℕ} (sch : NLAFixedRankMatrix.Scheme qm wm) := sequenceProgram (boundedRankSource sch) paidRankMoments
theorem measure_original_logged_rank {qm wm:ℕ}(sch:NLAFixedRankMatrix.Scheme qm wm)(hq:2≤qm) {p:Parameters}{A base:CMatrix p.n}{j k G K d τ r₀ l₀:ℕ}{ref ready sel s:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(pc:s.pc=0)
    (book:LoggedReference p k G (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) s)
    (bases:BasesBeforeLog p.n G s)(size:k+1≤p.n)(fuel:k≤T p)(within:k≤K)(limit:s.indices 107710=K)
    (ds:d≤p.n)(oldD:SourceData p.n r₀ l₀)(floors:Bool→ℕ)(Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let vals:=physicalValues p.n ref
    let head:=storedTerm p.n G s.memory
    let B:=currentMatrix (X*(diagonal vals+coord head)*W) X W (recordBase p.n G 1) k s.memory
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let levels:=orderedLevel lv
    let start:=recordBase p.n G (K+1)
    let finish:=start+4*(p.n*p.n)
    ‖B‖≤3/2 → G0 p≤‖B.charpoly.discr‖ → (∀i,((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖B.charpoly.eval (vals i)‖) →
    CachedReferenceFactors lv X W s Q R U V q raw → ReferenceHeadView lv X W vals (fun side=>if side then V else R) d (s.indices 180013) s → SignGroupDirectory levels s →
    s.indices 120002+2*p.n*p.n≤start → s.indices 120003+2*p.n*p.n≤start → s.indices 120004+2*p.n≤start →
    finish≤s.indices 114003 → finish≤s.indices 114352 → finish≤s.indices 180013 → finish≤s.indices 183040 →
    (∀side,finish≤s.indices (trianglePort side) ∧ s.indices (trianglePort side)+2*(p.n*p.n)≤s.indices 183040) →

    d=highCount levels τ → oldD.eigenvals=vals → 0<s.registers 106180 →
    (∀side,QRPrefix le_rfl (fun i=>observedSource side X W (sortedPermutation lv i))
       (fun i=>2^levels i) (if side then U else Q) (if side then V else R)) →
    SpatialBankWords p.n d τ (momentPrecision τ p.n) s →
    (∀side,ResidentSpatialSide side (sortedLowPole oldD lv side d) (momentPrecision τ p.n) (τ+14)
       (floors side) (s.indices (gramDirectoryPort side)) (extendR (if side then V else R)) s) →
    (∀side,IntegerGramBank p.n d (momentPrecision τ p.n) (extendR (if side then V else R)) (s.indices (mantissaPort side)) s) →
    (∀side,s.indices 183049≤s.indices (gramDirectoryPort side) ∧ s.indices 183049≤floors side ∧ s.indices 183049≤s.indices (mantissaPort side)) →
    ∃ (u v h t compact r l hr hl addr : ℕ) (out f ent : MachineState) (D : SourceData p.n r l) (z : Fin p.n→ℂ) (pick : Selected D z)
      (live : recordBase p.n G (k+1)≤out.indices 31),
      let arena:=arenaOf _ _ _ _ live
      execute (boundedRankSource sch) (u+1+v+1+(h+1+t)+7*sourceAndDirectoryPorts.length+1+compact) s=some f ∧ Halted (boundedRankSource sch) f ∧
      u≤10000*(p.n+1)*(k+2)^2+15 ∧ v≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      addr=arena.R+2*p.n*(k+1)+146*(p.n+1) ∧ (h:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {ent with pc:=0} ∧
      t≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 qm wm p.n r d hr+wholeClock 32 qm wm p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      compact≤12*compactWords p.n r l+168 ∧ f.indices 31=addr+2*p.n+compactWords p.n r l ∧
      f.indices 31≤s.indices 31+1500*(p.n+1)^3 ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=B ∧ D.X₀=X ∧ D.W₀=W ∧ D.eigenvals=vals ∧ D.H=H p ∧
      ReachedGroupSources (p:=p) D finish ready out ∧ (∀side,tailAddress side out+21≤out.indices 183049) ∧
      s.indices 31≤out.indices 31 ∧ out.indices 31≤addr ∧ (∀x,x<out.indices 31 → f.memory x=out.memory x) ∧
      CallSource D z f ∧ HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) f ∧
      f.indices 140017+2*p.n≤f.indices 31 ∧ (∀side,f.indices (leasedSlot side)+p.n≤f.indices 31) ∧
      (∀i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv (fun x=>if x then V else R) ds side i) ∧
      f.indices 113707=addr ∧
      (∀x,s.indices 183040≤x → x<s.indices 31 → (∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → f.memory x=s.memory x) ∧
      (∀i∈persistentHeadPorts,f.indices i=s.indices i) ∧ (∀i∈sourceAndDirectoryPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      (∀i∈[180012,180013,183040,183041,183049],f.indices i=out.indices i) ∧
      (∀x,x<s.indices 31 → (x<start ∨ finish≤x) → (x<s.indices 183040 ∨ s.indices 183049≤x) → f.memory x=s.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ (∀i j,z i≠D.eigenvals j) ∧
      ∃ (measurement:ℕ)(g:MachineState)(ranks:Bool→ℕ),
        let M:=max (ranks false) (ranks true)
        execute (originalMeasuredRank sch) ((u+1+v+1+(h+1+t)+7*sourceAndDirectoryPorts.length+1+compact)+1+(measurement+7*savedMomentPorts.length)) s=some g ∧
        Halted (originalMeasuredRank sch) g ∧ RealMomentSource D z pick (queryWidth (τ+14) M (taylorDepth τ p.n)+1) g ∧
        CallSource D z g ∧ HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) g ∧
        (∀side,ranks side≤min (p.n-d) (numeratorWidth side r l)) ∧
        measurement≤16000*(p.n+1)*(k+2)^2*(p.L+1)+1+measuredSourceClock (τ+14) p.n (p.n-d) (momentPrecision τ p.n) (taylorDepth τ p.n) (ranks false) (ranks true) (f.indices 31+400*(p.n+1)^2) ∧
        f.indices 31≤g.indices 31 ∧ g.indices 31≤f.indices 31+400*(p.n+1)^2+measuredSourceAllocation p.n (p.n-d) (τ+14) (taylorDepth τ p.n) M ∧
        (∀x,x<f.indices 31 → g.memory x=f.memory x) ∧ ∀i∈savedMomentPorts,g.indices i=f.indices i ∧ g.registers i=f.registers i:=by
  intro X W vals seed B lv levels start finish norm disc poles fact head dir xl wl zl nf sf df af dense hd vals0 rad qr bank sides ints positions
  subst d
  obtain ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,halt,pu,pv,ad,ph,pt,bc,front,cap,rpos,rk,lpos,lk,db,dx,dw,dv,dh,
    sources,tail,oldtop,rawtop,words,call,hm,pSpan,hSpan,pv2,hv,node,mask,hp,ports,outPorts,frame,inj,near,cl,apart⟩ :=
    bounded_rank_source sch hq obs flag pc book bases size fuel within limit ds Q R U V q raw
      norm disc poles fact head dir xl wl zl nf sf df af dense
  refine ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,halt,pu,pv,ad,ph,pt,bc,front,cap,rpos,rk,lpos,lk,db,dx,dw,dv,dh,
    sources,tail,oldtop,rawtop,words,call,hm,pSpan,hSpan,pv2,hv,node,mask,hp,ports,outPorts,frame,inj,near,cl,apart,?_⟩
  let a:MachineState:={f with pc:=0}
  have ah : HeadMemory D z pick lv (fun side=>if side then V else R) _ (out.indices 180013) (out.indices 31) a :=
    hm.move_data (by rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have ac : CallSource D z a :=call.move (fun _ _=>rfl) (by rfl) (fun _ _=>rfl)
  have se:=fact.tailLives false
  change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at se
  have grow:s.indices 31≤a.indices 31:=by change s.indices 31≤f.indices 31; omega
  obtain ⟨sb,rb⟩:=bounded_rank_spatial_books (stageStart:=start) (stageEnd:=finish) oldD D lv floors
    (fun side=>if side then V else R) z pick (dv.trans vals0.symm) ah bank sides ints (by omega)
    (fun side=>(positions side).1) (fun side=>(positions side).2.1) (fun side=>(positions side).2.2) grow frame ports
  have room (side:Bool):a.indices (headPort side)+p.n≤a.indices 31:=by cases side <;> first | exact hSpan false | exact hSpan true
  have pos : 0<a.registers 106180 :=by change 0<f.registers 106180;rw [(ports 106180 (by decide)).2];exact rad
  obtain ⟨w,g,ranks,go,stop,realSrc,trueCall,trueHead,caps,rate,up,space,old,headers⟩ :=
    protected_bounded_current_moments (τ:=τ) obs flag D z pick dx dw dv cl (db ▸ norm)
      (fun side=>if side then U else Q) (fun side=>if side then V else R) floors k
      (rk.trans size) (lk.trans size) rk lk (rfl:a.pc=0) pos pSpan pv2 qr ah ac sb (fun side=>(rb side).1) (fun side=>(rb side).2) room hv
  let ret:=relocateState (boundedRankSource sch).length g
  have rc : CallSource D z ret :=trueCall.move (fun _ _=>rfl) (by rfl) (fun _ _=>rfl)
  have rh : HeadMemory D z pick lv (fun side=>if side then V else R) _ (out.indices 180013) (out.indices 31) ret :=
    trueHead.move_data (by rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  exact ⟨w,ret,ranks,execute_sequence _ _ _ _ _ _ _ run halt go,halted_sequence _ _ _ stop,
    moment_source_same_storage realSrc rfl rfl rfl,rc,rh,caps,rate,up,space,old,headers⟩
end NLARootBatch.ReferenceStarter
end
