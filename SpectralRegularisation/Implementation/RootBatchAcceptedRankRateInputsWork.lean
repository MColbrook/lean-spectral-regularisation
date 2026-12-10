module

public import SpectralRegularisation.Implementation.RootBatchMeasuredRootRateFromQueryWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedGroupStaticDescriptorFrameWork
public import SpectralRegularisation.Implementation.RootBatchQueryAndPoleAddressesWork
public import SpectralRegularisation.Implementation.RootBatchProtectedQueryPublicationWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedGroupSourceWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchGroupQueryReferenceAddressesWork
public import SpectralRegularisation.Implementation.RootBatchRankSourceOriginalPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchRankSourceAndDirectoryGuardWork
public import SpectralRegularisation.Implementation.RootBatchDoubleRelocationReadWork
public import SpectralRegularisation.Implementation.RootBatchRankSourceSpatialPortGuardWork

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
theorem accepted_rank_query_rates_and_memory {qm wm:ℕ}(sch:NLAFixedRankMatrix.Scheme qm wm)(hq:2≤qm) {p:Parameters}{A base:CMatrix p.n}{j k G K d:ℕ}{ref ready sel s:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(pc:s.pc=0)
    (book:LoggedReference p k G (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) s)
    (bases:BasesBeforeLog p.n G s)(size:k+1≤p.n)(fuel:k≤T p)(within:k≤K)(limit:s.indices 107710=K)
    (ds:d≤p.n)(Q R U V:CMatrix p.n)(q:Bool→ℕ→ℕ)(raw:Bool→ℕ→ℕ→ℂ):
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
    ∃ (u v h t r l hr hl addr:ℕ) (out f ent:MachineState) (D:SourceData p.n r l) (z:Fin p.n→ℂ) (pick:Selected D z)
      (live:recordBase p.n G (k+1)≤out.indices 31),
      let arena:=arenaOf _ _ _ _ live
      execute (sourcesForCompleteAtlas sch) (u+1+v+1+(h+1+t)+7*sourceAndDirectoryPorts.length) s=some f ∧
      Halted (sourcesForCompleteAtlas sch) f ∧
      u≤10000*(p.n+1)*(k+2)^2+15 ∧ v≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      addr=arena.R+2*p.n*(k+1)+146*(p.n+1) ∧ (h:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {ent with pc:=0} ∧ (ent.indices 0=p.n ∧ ent.indices 1=k+1 ∧ ent.indices 91010=p.L ∧ ent.indices 31+146*(p.n+1)=addr) ∧
      t≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 qm wm p.n r d hr+wholeClock 32 qm wm p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=B ∧ D.X₀=X ∧ D.W₀=W ∧ D.eigenvals=vals ∧ D.H=H p ∧
      ReachedGroupSources (p:=p) D finish ready out ∧ (∀side,tailAddress side out+21≤out.indices 183049) ∧
      s.indices 31≤out.indices 31 ∧ out.indices 31≤f.indices 31 ∧ (∀x,x<out.indices 31 → f.memory x=out.memory x) ∧
      CallSource D z f ∧ HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) f ∧
      f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv (fun x=>if x then V else R) ds side i) ∧
      f.indices 113707=addr ∧ out.indices 31≤addr ∧
      (∀x,s.indices 183040≤x → x<s.indices 31 → (∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i) → f.memory x=s.memory x) ∧
      out.indices 31≤s.indices 31+500*(p.n+1)*(k+2)+2*(groupCount levels*(200*(p.n+1)^2)) ∧
      addr≤s.indices 31+2*(groupCount levels*(200*(p.n+1)^2))+1000*(p.n+1)*(k+2) ∧
      LoggedReference p k G X W vals f ∧ BasesBeforeLog p.n G f ∧
      (∀i∈persistentHeadPorts,f.indices i=s.indices i) ∧ (∀i∈sourceAndDirectoryPorts,f.indices i=s.indices i ∧ f.registers i=s.registers i) ∧
      (∀i∈[180012,180013,183040,183041,183049],f.indices i=out.indices i) ∧
      (∀x,x<s.indices 31 → (x<start ∨ finish≤x) → (x<s.indices 183040 ∨ s.indices 183049≤x) → f.memory x=s.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro X W vals seed B lv levels start finish norm disc poles fact head dirs xl wl zl nf sf df af dense
  obtain ⟨u,v,r,l,b,D,run,hb,pu,pv,rp,rk,lp,lk,db,dx,dw,dl,dh,groups,factors,tail,grow,scene,view,tight,groupPorts,stamp,ports,below,above,middle⟩:=
    accepted_group_static_descriptor_frame obs flag pc book bases size fuel within limit Q R U V q raw
      (by linarith only [norm]) disc poles fact head dirs xl wl zl nf sf df af dense
  obtain ⟨h,t,hr,hl,addr,f,ent,E,z,pick,hRun,hStop,adr,cost,abi,rate,actualAddr,eb,ex',ew,el,eh,forE,call,table,sep,split,front,part,heads,prior,hdr,inj,near,cl,apart⟩:=
    actual_query_and_reference_rate_inputs sch hq obs flag D ds scene groups dx dw dl dh (by rw [db];exact norm) view
  have reset:({relocateState sourceAndSave.length b with pc:=0}:MachineState)={b with pc:=0}:=rfl
  rw [←reset] at hRun
  let ff:=relocateState currentGroupsAndSource.length (relocateState growingRoot.length f)
  have ex:execute (actualRankSources sch) (u+1+v+1+(h+1+t)) s=some ff:=execute_sequence _ _ _ _ _ _ _ run hb hRun
  have stop:Halted (actualRankSources sch) ff:=halted_sequence _ _ _ hStop
  have resetS:({s with pc:=0}:MachineState)=s:=by cases s;simpa using pc.symm
  have call0:CallSource E z ff:=call.move (fun _ _=>rfl) (by rfl) (fun _ _=>rfl)
  have head0:HeadMemory E z pick lv (fun side=>if side then V else R) d (b.indices 180013) (b.indices 31) ff:=
    table.move_data (by rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have ex0:execute (actualRankSources sch) (u+1+v+1+(h+1+t)) {s with pc:=0}=some ff:=Eq.mpr (congrArg (fun (x:MachineState)=>execute (actualRankSources sch) (u+1+v+1+(h+1+t)) x=some ff) resetS) ex
  obtain ⟨g,eg,hg,call1,head1,mem0,top0,atWord,kept,other⟩:=protected_source_keeps_reference_addresses (a:=s) (f:=ff) (t:=u+1+v+1+(h+1+t)) (D:=E) (z:=z) (pick:=pick) sch ex0 stop call0 head0
  have mem:g.memory=f.memory:=mem0.trans (relocated_memory_twice currentGroupsAndSource.length growingRoot.length f)
  have top:g.indices 31=f.indices 31:=top0.trans (relocated_index_twice currentGroupsAndSource.length growingRoot.length 31 f)
  have query:g.indices 113707=addr:=(protected_query_publication sch ex0 stop eg hg).trans
    ((relocated_index_twice currentGroupsAndSource.length growingRoot.length 113707 f).trans actualAddr)
  rw [resetS] at eg
  have pos(i:ℕ)(hi:i∈[140017,187480,187481]):g.indices i=f.indices i:=(atWord i hi).trans (relocated_index_twice currentGroupsAndSource.length growingRoot.length i f)
  have oldPort(i:ℕ)(hi:i∈persistentHeadPorts):g.indices i=s.indices i:=
    (other i hi).trans ((relocated_index_twice currentGroupsAndSource.length growingRoot.length i f).trans ((hdr i hi).trans (groupPorts i hi)))
  have regs(i:ℕ)(hi:i∈growingReferencePorts):g.indices i=s.indices i:=by
    by_cases h:i∈persistentHeadPorts
    · exact oldPort i h
    · apply (kept i ?_).1
      have check:∀ j∈growingReferencePorts,j∉persistentHeadPorts → j∈sourceAndDirectoryPorts:=by decide +kernel
      exact check i hi h
  have cumulative:s.indices 31≤g.indices 31:=grow.trans (table.bound.trans_eq top.symm)
  have old(x:ℕ)(hx:x<start):g.memory x=s.memory x:=by
    rw [mem,prior x ?_];exact below x hx
    apply lt_of_lt_of_le hx
    have rr:=fact.tailLives false
    have hh:=fact.frontier
    change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at rr
    change s.indices 183049≤s.indices 31 at hh
    have hw:start≤finish:=by dsimp only [finish];omega
    exact hw.trans (af.trans (by omega))
  have before:recordBase p.n G (k+1)≤start:=Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
  have logbook:=book.from_log_prefix bases before cumulative old regs
  have liveBases:BasesBeforeLog p.n G g:=⟨by rw [regs 120002 (by decide)];exact bases.right,
    by rw [regs 120003 (by decide)];exact bases.left,by rw [regs 131141 (by decide)];exact bases.nodes⟩
  have addrB:=next_root_pointer_budget p.n (k+1) G (s.indices 31+2*(groupCount levels*(200*(p.n+1)^2))) (b.indices 31) scene.ref.logLive size (by
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tight)
  have baseAddr:b.indices 31≤addr:=by
    rw [adr]
    have used:=pencil_workspace p.n (k+1) G (b.indices 31) scene.ref.logLive
    omega
  have mask(x:ℕ)(startAt:s.indices 183040≤x)(lt:x<s.indices 31)(clear:∀(side:Bool)(g:Fin (groupCount levels)) i,isThinOffset i →
       x≠(if side then s.indices 183041 else s.indices 183040)+21*g.val+i):g.memory x=s.memory x:=by
    rw [mem,prior x (lt.trans_le grow)];exact stamp x startAt lt clear
  refine ⟨u,v,h,t,r,l,hr,hl,addr,b,g,ent,E,z,pick,scene.ref.logLive,eg,hg,pu,pv,adr,cost,abi,rate,rp,rk,lp,lk,eb.trans db,ex'.trans dx,ew.trans dw,el.trans dl,eh.trans dh,forE,tail,grow,
    table.bound.trans_eq top.symm,fun x hx=>(congrFun mem x).trans (prior x hx),call1,head1,?_,?_,?_,?_,?_,query,baseAddr,mask,tight,(by rw [adr];exact addrB),logbook,liveBases,oldPort,kept,?_,?_,inj,near,cl,apart⟩
  · rw [pos 140017 (by decide),pos 187480 (by decide)];exact sep
  · rw [pos 187480 (by decide),pos 187481 (by decide)];exact split
  · rw [top,pos 187481 (by decide)];exact front
  · intro i;rw [mem,pos 140017 (by decide)];exact part i
  · intro side i
    have ptr:g.indices (leasedSlot side)=f.indices (leasedSlot side):=pos _ (by cases side <;> decide)
    rw [mem,ptr];exact heads side i
  · intro i hi
    have h:i∈sourceAndDirectoryPorts:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
    exact (kept _ h).1.trans (ports _ hi).symm
  · intro x hx windows regions
    rw [mem]
    change f.memory x=s.memory x
    rw [prior x (hx.trans_le grow)]
    rcases windows with h|h
    · exact below x h
    · rcases regions with l|u
      · exact middle x h l
      · exact above x u hx
end NLARootBatch.ReferenceStarter
end
