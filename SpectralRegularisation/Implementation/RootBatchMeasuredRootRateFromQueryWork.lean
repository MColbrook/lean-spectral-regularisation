module

public import SpectralRegularisation.Implementation.RootBatchGrowingRootMeasuredLevelWork
public import SpectralRegularisation.Implementation.RootBatchRestoredQueryActualAddressWork
public import SpectralRegularisation.Implementation.RootBatchRestoredHeadReferenceAddressesWork
public import SpectralRegularisation.Implementation.RootBatchCertifiedRootsAndHeadsAfterGroupRefreshWork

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
open NLARootBatch.ReferenceStarter
theorem actual_query_and_reference_rate_inputs {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)
    {p:Parameters}{A base:CMatrix p.n}{j k bank F d r l bound:ℕ}{ref ready sel b:MachineState}{R:Bool→CMatrix p.n}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(D:SourceData p.n r l)(ds:d≤p.n)
    (scene:OrdinaryGrowingSource D k bank b)(groups:ReachedGroupSources (p:=p) D bound ready b)
    (dx:D.X₀=physicalX p.n ref)(dw:D.W₀=physicalW p.n ref)(dl:D.eigenvals=physicalValues p.n ref)(dh:D.H=H p)(norm:‖D.B‖≤3/2):
    let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let arena:=arenaOf p.n (k+1) bank (b.indices 31) scene.ref.logLive
    ReferenceHeadView lv D.X₀ D.W₀ D.eigenvals R d F b →
    ∃(v t hr hl addr:ℕ)(f entry:MachineState)(E:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected E z),
      execute (rootsAndHeads sch) (v+1+t) {b with pc:=0}=some (relocateState growingRoot.length f) ∧
      Halted (rootsAndHeads sch) (relocateState growingRoot.length f) ∧ addr=arena.R+2*p.n*(k+1)+146*(p.n+1) ∧
      (v:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {entry with pc:=0} ∧ (entry.indices 0=p.n ∧ entry.indices 1=k+1 ∧ entry.indices 91010=p.L ∧ entry.indices 31+146*(p.n+1)=addr) ∧
      t≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 q w p.n r d hr+wholeClock 32 q w p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      f.indices 113707=addr ∧ E.B=D.B ∧ E.X₀=D.X₀ ∧ E.W₀=D.W₀ ∧ E.eigenvals=D.eigenvals ∧ E.H=D.H ∧
      ReachedGroupSources (p:=p) E bound ready b ∧ CallSource E z f ∧ HeadMemory E z pick lv R d F (b.indices 31) f ∧
      f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing E (z i) (pick.rc i) (pick.lr i)) ∧
      (∀side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue E z pick lv R ds side i) ∧
      (∀x,x<b.indices 31 → f.memory x=b.memory x) ∧ (∀i∈persistentHeadPorts,f.indices i=b.indices i) ∧ Function.Injective z ∧ (∀i,‖z i-E.μ i‖≤eta p*E.H⁻¹^(100*p.n)) ∧
      (∀i,‖z i-E.μ i‖≤E.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠E.eigenvals j:=by
  intro lv arena view
  let c:MachineState:={b with pc:=0}
  have book:=actual_head_tables scene view
  have resident:OriginalHeadTables D lv R d F (b.indices 31) c :=
    ⟨book.dim,book.cut,fun side=>(book.bank side).move rfl le_rfl (fun _ _=>rfl),
      book.source.transport book.source.live (fun _ _=>rfl) (fun _ _=>rfl),book.numer.transport (fun _ _=>rfl) (fun _ _=>rfl),book.bound⟩
  have matrix:D.B=D.X₀*(diagonal D.eigenvals+∑ i:Fin (k+1),coord (ledgerTerms (storedTerm p.n bank b.memory) (recordBase p.n bank 1) k b.memory i))*D.W₀:=by
    rw [scene.mat];exact ledger_coords _ _ _ _ _ _ _
  obtain ⟨v,g,entry,E,eg,hg,cost,abi,levelRead,eb,ewx,eww,el,eq,ef,es,eh,prior,idx,cache,nodeRoom,fr,fine⟩:=
    roots_with_actual_level c rfl D scene.ref.dim scene.ref.count scene.ref.records scene.ref.precision dh scene.ref.logLive scene.ref.nodeLive scene.ref.xLive scene.ref.yLive
      scene.ref.XLive scene.ref.WLive scene.ref.xview scene.ref.wview scene.ref.nodes matrix D.inverse D.matrixNorm D.referenceNorm
  have p0:b.indices 31≤arena.R+2*p.n*(k+1):=by rw [pencil_workspace];omega
  have addr:g.indices 96081=arena.R+2*p.n*(k+1)+146*(p.n+1):=by
    change g.indices 31=arena.R+2*p.n*(k+1)+146*(p.n+1)+2*p.n at fr;omega
  have grow:c.indices 31≤g.indices 31:=by change g.indices 31=arena.R+2*p.n*(k+1)+146*(p.n+1)+2*p.n at fr;change b.indices 31≤_;omega
  let s:MachineState:={g with pc:=0}
  obtain ⟨t,hr,hl,f,pick,ee,he,rate,call,B,sep,lease,finalTop,pairs,heads,mem,hp,inj,cl,apart⟩:=
    returned_head_reference_addresses sch hq obs flag ds D E c s rfl scene.ref.n0 scene.ranks.1 scene.ranks.2
      ⟨scene.stored.nodes,scene.stored.q,scene.stored.f,scene.stored.leftFactor,scene.stored.x,scene.stored.w⟩ scene.live ⟨el,eq,ef,es,ewx,eww⟩ idx grow prior nodeRoom.le
      (el.trans dl) (eww.trans dw) (by rw [eb];exact norm) resident cache fine
  have ptr:=restored_query_actual_address sch hq obs flag ds D E c s rfl scene.ref.n0 scene.ranks.1 scene.ranks.2
      ⟨scene.stored.nodes,scene.stored.q,scene.stored.f,scene.stored.leftFactor,scene.stored.x,scene.stored.w⟩ scene.live ⟨el,eq,ef,es,ewx,eww⟩ idx grow prior nodeRoom.le
      (el.trans dl) (eww.trans dw) (by rw [eb];exact norm) resident cache fine ee he
  have seq:=execute_sequence growingRoot (restoredHeadPairProgram sch) _ _ _ _ _ eg hg ee
  have hold:=halted_sequence growingRoot (restoredHeadPairProgram sch) _ he
  let z0:=NLAFFTClientResolventStoredSourceData.vectorWords p.n g.memory (g.indices 96081)
  exact ⟨v,t,hr,hl,g.indices 96081,f,entry,E,z0,pick,seq,hold,addr,cost,⟨abi.size,abi.width,levelRead,by rw [abi.front,addr]⟩,rate,ptr,eb,ewx,eww,el,eh,
    groups.of_same_reference ewx eww eq es el,call,B,sep,lease,finalTop,pairs,heads,
    (fun x hx=>(mem x (hx.trans_le grow)).trans (prior x hx)),(fun i hi=>(hp i hi).trans (cache i hi)),inj,fine,cl,apart⟩
end NLARootBatch.Log.Pack
end
