module

public import SpectralRegularisation.Implementation.RootBatchReusableMatchedHeadRunWork
public import SpectralRegularisation.Implementation.RootBatchGrowingRootHeadPortWork
public import SpectralRegularisation.Implementation.RootBatchLoggedQueryWorkspaceBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ReferenceTransport NLARootBatch.FactoredPerturbation NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open NLARootBatch.ExactHead NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLAResolventVectorAccuracy
open NLAFFTClientCauchyDenseTailData
open scoped Matrix.Norms.L2Operator
def executedHistoryHeads {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram sourceAndSave (sequenceProgram growingRoot (restoredHeadPairProgram sch))
theorem resumed_heads_and_pairing_from_accepted_records {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j k bank F d:ℕ}{ref ready sel:MachineState}{R:Bool→CMatrix p.n}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(a:MachineState)(pc:a.pc=0)
    (h:LoggedReference p k bank (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) a)(short:k+1≤p.n)(fuel:k≤T p)(ds:d≤p.n):
    let M:=logMatrix (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) k bank a.memory
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    ReferenceHeadView lv (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) R d F a →
    ‖M‖≤3/2 → G0 p≤‖M.charpoly.discr‖ → (∀i,((2:ℝ)^(NLARootBatch.ReferenceStarter.starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖M.charpoly.eval (physicalValues p.n ref i)‖) →
    ∃(u v t r l hr hl G addr:ℕ)(f entry:MachineState)(D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(live:recordBase p.n bank (k+1)≤G),
      let arena:=arenaOf _ _ _ _ live
      execute (executedHistoryHeads sch) (u+1+(v+1+t)) a=some (relocateState sourceAndSave.length (relocateState growingRoot.length f)) ∧ Halted (executedHistoryHeads sch) (relocateState sourceAndSave.length (relocateState growingRoot.length f)) ∧
      u≤10000*(p.n+1)*(k+2)^2+15 ∧ G≤a.indices 31+500*(p.n+1)*(k+2) ∧
      addr=arena.R+2*p.n*(k+1)+146*(p.n+1) ∧ addr≤a.indices 31+1000*(p.n+1)*(k+2) ∧
      (v:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {entry with pc:=0} ∧
      t≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+wholeClock 32 q w p.n r d hr+wholeClock 32 q w p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=M ∧ D.X₀=physicalX p.n ref ∧ D.W₀=physicalW p.n ref ∧ D.eigenvals=physicalValues p.n ref ∧ D.H=H p ∧
      CallSource D z f ∧ HeadMemory D z pick lv R d F G f ∧ f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀ i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀ side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv R ds side i) ∧
      (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧ Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro M lv frozen norm discr floors
  obtain ⟨u,r,l,b,D,ex,hb,paid,cap,rp,rk,lp,lk,db,dx,dw,dl,dh,scene,up,old⟩:=bounded_ordinary_growing_source obs flag a pc h short fuel (by linarith only [norm]) discr floors
  let c:MachineState:={b with pc:=0}
  let arena:=arenaOf p.n (k+1) bank (b.indices 31) scene.ref.logLive
  have view:=frozen.move up old (source_keeps_head_reads ex)
  rw [←dx,←dw,←dl] at view
  have book:=actual_head_tables scene view
  have resident:OriginalHeadTables D lv R d F (b.indices 31) c :=
    ⟨book.dim,book.cut,fun side=>(book.bank side).move rfl le_rfl (fun _ _=>rfl),
      book.source.transport book.source.live (fun _ _=>rfl) (fun _ _=>rfl),book.numer.transport (fun _ _=>rfl) (fun _ _=>rfl),book.bound⟩
  have matrix:D.B=D.X₀*(diagonal D.eigenvals+∑ i:Fin (k+1),coord (ledgerTerms (storedTerm p.n bank b.memory) (recordBase p.n bank 1) k b.memory i))*D.W₀:=by
    rw [scene.mat];exact ledger_coords _ _ _ _ _ _ _
  obtain ⟨v,g,entry,E,eg,hg,cost,abi,eb,ewx,eww,el,eq,ef,es,eh,prior,idx,cache,nodeRoom,fr,fine⟩:=
    fresh_roots_with_head_ports c rfl D scene.ref.dim scene.ref.count scene.ref.records scene.ref.precision dh scene.ref.logLive scene.ref.nodeLive scene.ref.xLive scene.ref.yLive
      scene.ref.XLive scene.ref.WLive scene.ref.xview scene.ref.wview scene.ref.nodes matrix D.inverse D.matrixNorm D.referenceNorm
  have p0:b.indices 31≤arena.R+2*p.n*(k+1):=by rw [pencil_workspace];omega
  have addr:g.indices 96081=arena.R+2*p.n*(k+1)+146*(p.n+1):=by
    change g.indices 31=arena.R+2*p.n*(k+1)+146*(p.n+1)+2*p.n at fr;omega
  have grow:c.indices 31≤g.indices 31:=by change g.indices 31=arena.R+2*p.n*(k+1)+146*(p.n+1)+2*p.n at fr;change b.indices 31≤_;omega
  let s:MachineState:={g with pc:=0}
  obtain ⟨t,hr,hl,f,pick,ee,he,rate,call,B,sep,lease,finalTop,pairs,heads,mem,inj,cl,apart⟩:=
    emit_matched_root_heads sch hq obs flag ds D E c s rfl scene.ref.n0 scene.ranks.1 scene.ranks.2
      ⟨scene.stored.nodes,scene.stored.q,scene.stored.f,scene.stored.leftFactor,scene.stored.x,scene.stored.w⟩ scene.live ⟨el,eq,ef,es,ewx,eww⟩ idx grow prior nodeRoom.le
      (el.trans dl) (eww.trans dw) (by rw [eb,db];exact norm) resident cache fine
  have seq:=execute_sequence growingRoot (restoredHeadPairProgram sch) _ _ _ _ _ eg hg ee
  have hold:=halted_sequence growingRoot (restoredHeadPairProgram sch) _ he
  have logAddr:=next_root_pointer_budget p.n (k+1) bank (a.indices 31) (b.indices 31) scene.ref.logLive short cap
  let z0:=NLAFFTClientResolventStoredSourceData.vectorWords p.n g.memory (g.indices 96081)
  refine ⟨u,v,t,r,l,hr,hl,b.indices 31,g.indices 96081,f,entry,E,z0,pick,scene.ref.logLive,execute_sequence sourceAndSave _ _ _ _ _ _ ex hb seq,
    halted_sequence _ _ _ hold,paid,cap,addr,addr.le.trans logAddr,cost,rate,rp,rk,lp,lk,eb.trans db,ewx.trans dx,eww.trans dw,el.trans dl,eh.trans dh,
    call,B,sep,lease,finalTop,pairs,heads,?_,inj,fine,cl,apart⟩
  · intro x hx;exact (mem x ((hx.trans_le up).trans_le grow)).trans ((prior x (hx.trans_le up)).trans (old x hx))
end NLARootBatch.Log.Pack
end
