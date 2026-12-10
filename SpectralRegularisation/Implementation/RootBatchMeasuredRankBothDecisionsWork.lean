module

public import SpectralRegularisation.Implementation.RootBatchCountedRankFromAcceptedHistoryWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredRankFromAcceptedHistoryWork
public import SpectralRegularisation.Implementation.RootBatchRankActualMomentsToSharedCountWork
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
open NLARootBatch.ActualTrial NLARootBatch.Log.Correction NLARootBatch.LaneGuard
theorem choose_from_original_logged_rank {qm wm:ℕ}(sch:NLAFixedRankMatrix.Scheme qm wm)(hq:2≤qm) {p:Parameters}{A base:CMatrix p.n}{j k G K d τ r₀ l₀:ℕ}{ref ready sel s:MachineState}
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
    s.indices 130801=recordBase p.n G 1 → s.indices 118000+2*(p.n*p.n)≤start → s.registers 106180=p.radius →
    s.registers 90000=p.delta → s.indices 107700=paperM p.n p.depth →
    StoredMatrix (X*diagonal vals*W) 120001 s → s.indices 120001+2*p.n*p.n≤start →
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
        (∀x,x<f.indices 31 → g.memory x=f.memory x) ∧ (∀i∈savedMomentPorts,g.indices i=f.indices i ∧ g.registers i=f.registers i) ∧
        let width:=queryWidth (τ+14) M (taylorDepth τ p.n)+1
        let pre:=u+1+v+1+(h+1+t)+7*sourceAndDirectoryPorts.length+1+compact+1+(measurement+7*savedMomentPorts.length)
        let a:MachineState:={g with pc:=0}
        LoggedReference p k G X W vals g ∧ BasesBeforeLog p.n G g ∧
        ExitSource (p:=p) D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) k G g ∧
        StoredPencilEntries p D X W G k g ∧ physicalE p.n g=physicalE p.n s ∧
        proxyMatrix (physicalE p.n g) (recordBase p.n G 1) k g.memory=proxyMatrix (physicalE p.n s) (recordBase p.n G 1) k s.memory ∧
        StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 g ∧
        (∀i∈sourceAndDirectoryPorts,g.indices i=s.indices i ∧ g.registers i=s.registers i) ∧
        (∀i∈persistentHeadPorts,g.indices i=s.indices i) ∧
        StaticRankMemory levels G finish s g ∧
        ∃ (count:ℕ)(selected:MachineState)(score:Fin p.n→ℝ),
        execute (originalCountedRank sch) (pre+1+count) s=some selected ∧ Halted (originalCountedRank sch) selected ∧
        count≤2000*(p.n+1)*(width+1)^2+15*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+42+7*fullMeasurePorts.length ∧
        FrozenMeasuredScores (p:=p) D score (markedLabels score (NLARootLocalStagePotential.M p)).toFinset selected ∧
        TargetCountWords D z pick width g selected score ∧
        ExitSource (p:=p) D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) k G selected ∧
        StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 selected ∧
        proxyMatrix (physicalE p.n selected) (recordBase p.n G 1) k selected.memory=
          proxyMatrix (physicalE p.n g) (recordBase p.n G 1) k g.memory ∧
        selected.indices 31=g.indices 31+136*p.n+8*width+4 ∧
        ∀i∈fullMeasurePorts,selected.indices i=g.indices i ∧ selected.registers i=g.registers i :=by
  intro X W vals seed B lv levels start finish norm disc poles fact head dir xl wl zl nf sf df af dense hd vals0 rad qr bank sides ints positions first energy radius delta m baseline baseSpan
  obtain ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,halt,pu,pv,ad,ph,pt,bc,front,cap,rpos,rk,lpos,lk,db,dx,dw,dv,dh,
    sources,tail,oldtop,rawtop,words,call,hm,pSpan,hSpan,pv2,hv,node,mask,hp,ports,outPorts,frame,inj,near,cl,apart,
    measure,g,ranks,go,stop,src,callG,headG,caps,rate,up,space,old,headers⟩ :=
    measure_original_logged_rank sch hq obs flag pc book bases size fuel within limit ds oldD floors Q R U V q raw
      norm disc poles fact head dir xl wl zl nf sf df af dense hd vals0 rad qr bank sides ints positions
  refine ⟨u,v,h,t,c,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,run,halt,pu,pv,ad,ph,pt,bc,front,cap,rpos,rk,lpos,lk,db,dx,dw,dv,dh,
    sources,tail,oldtop,rawtop,words,call,hm,pSpan,hSpan,pv2,hv,node,mask,hp,ports,outPorts,frame,inj,near,cl,apart,
    measure,g,ranks,go,stop,src,callG,headG,caps,rate,up,space,old,headers,?_⟩
  let a:MachineState:={g with pc:=0}
  obtain ⟨gs,gp⟩:=header_after_real_moments hp ports headers
  have se:=fact.tailLives false
  change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at se
  have endAt:=fact.frontier
  change s.indices 183049≤s.indices 31 at endAt
  have st0:G≤start:=by dsimp only [start,recordBase];omega
  have st1:start≤finish:=by dsimp only [finish];omega
  have span:recordBase p.n G (k+1)≤start:=by
    dsimp only [start,recordBase];gcongr
  have grow:s.indices 31≤f.indices 31:=by omega
  have preserved:∀i,i<start → g.memory i=s.memory i:=fun i hi=>(old i (by omega)).trans (frame i (by omega) (Or.inl hi) (Or.inl (by omega)))
  obtain ⟨bookG,basesG,exitG,pencil,proxy,pr,bm,ticks,final,score,ce,ch,bill,ef,bf,fs,pr0,capQ,frontQ,read,tc,ctrl⟩:=
    count_after_snapshot book bases span (grow.trans up) preserved gs gp db dx dw dv first energy (by omega) radius delta
      headG callG baseline baseSpan cl inj src m
  have static:=StaticRankMemory.from_rank_query st0 st1 af (by omega: s.indices 183040≤s.indices 183049) endAt frame mask
  have carry:=static.and_prefix (by omega:G≤s.indices 31) (by omega:s.indices 183040≤s.indices 31) (fun i hi=>old i (hi.trans_le grow))
  let ret:=relocateState (originalMeasuredRank sch).length final
  have fre:FrozenMeasuredScores (p:=p) D score (markedLabels score (NLARootLocalStagePotential.M p)).toFinset ret:=fs.after_prefix le_rfl (fun _ _=>rfl) rfl rfl rfl rfl
  have er:ExitSource (p:=p) D z pick lv (fun side=>if side then V else R) _ (out.indices 180013) (out.indices 31) k G ret:=
    ⟨ef.head.move le_rfl (fun _ _=>rfl) (fun _ _=>rfl),ef.call.move (fun _ _=>rfl) le_rfl (fun _ _=>rfl),ef.dimension,ef.count,ef.bankAddress,ef.records,ef.proxySpan,ef.level,ef.radius,ef.delta⟩
  have br:StoredMatrix (D.X₀*diagonal D.eigenvals*D.W₀) 120001 ret:=⟨bf.live,bf.words⟩
  have constCount:TargetCountWords D z pick _ g ret score:=
    ⟨tc.size,tc.oldNodes,tc.right,tc.left,tc.front,tc.count,tc.cap,tc.scoreLive,tc.threshold,tc.frame,tc.normWords,tc.scores⟩
  exact ⟨bookG,basesG,exitG,pencil,proxy,pr,bm,gs,gp,carry,ticks,ret,score,execute_sequence _ _ _ _ _ _ _ go stop ce,
    halted_sequence _ _ _ ch,bill,fre,constCount,er,br,pr0,frontQ,ctrl⟩
end NLARootBatch.ReferenceStarter
end
