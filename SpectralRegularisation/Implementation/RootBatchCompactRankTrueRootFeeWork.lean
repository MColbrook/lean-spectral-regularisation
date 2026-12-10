module

public import SpectralRegularisation.Implementation.RootBatchBoundedRankSourceFromHistoryWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedRankRateInputsWork
public import SpectralRegularisation.Implementation.RootBatchCompactCurrentRankWork
public import SpectralRegularisation.Implementation.RootBatchCompactRankPolynomialSpaceWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedRankQueryAndMemoryWork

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
theorem bounded_rank_root_fee {qm wm:ℕ}(sch:NLAFixedRankMatrix.Scheme qm wm)(hq:2≤qm) {p:Parameters}{A base:CMatrix p.n}{j k G K d:ℕ}{ref ready sel s:MachineState}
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

    ∃ (u v h t compact r l hr hl addr : ℕ) (out f ent : MachineState) (D : SourceData p.n r l) (z : Fin p.n→ℂ) (pick : Selected D z)
      (live : recordBase p.n G (k+1)≤out.indices 31),
      let arena:=arenaOf _ _ _ _ live
      execute (boundedRankSource sch) (u+1+v+1+(h+1+t)+7*sourceAndDirectoryPorts.length+1+compact) s=some f ∧ Halted (boundedRankSource sch) f ∧
      u≤10000*(p.n+1)*(k+2)^2+15 ∧ v≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      addr=arena.R+2*p.n*(k+1)+146*(p.n+1) ∧ (h:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {ent with pc:=0} ∧ (ent.indices 0=p.n ∧ ent.indices 1=k+1 ∧ ent.indices 91010=p.L ∧ ent.indices 31+146*(p.n+1)=addr) ∧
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
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro X W vals seed B lv levels start finish norm disc poles fact head dir xl wl zl nf sf df af dense
  obtain ⟨u,v,h,t,r,l,hr,hl,addr,out,a,ent,D,z,pick,live,run,halt,pu,pv,ad,ph,abi,pt,rp,rk,lp,lk,db,dx,dw,dv,dh,
    sources,tail,oldtop,rawtop,words,call,hm,pairspan,split,last,pair,heads,query,baseAddr,mask,_,addrb,_,_,hp,ports,outPorts,frame,inj,near,cl,apart⟩:=
    accepted_rank_query_rates_and_memory sch hq obs flag pc book bases size fuel within limit ds Q R U V q raw
      norm disc poles fact head dir xl wl zl nf sf df af dense
  have room:=fact.tailLives false
  have tailend:=fact.frontier
  change s.indices 183040+21*s.indices 180012+21≤s.indices 183049 at room
  change s.indices 183049≤s.indices 31 at tailend
  have metacap:=fact.metadata
  change s.indices 180013+5*p.n≤s.indices 183040 at metacap
  have idx:=outPorts 180013 (by decide)
  have oldDir:out.indices 180013=s.indices 180013:=idx.symm.trans (ports 180013 (by decide)).1
  let stage : MachineState:={a with pc:=0}
  have readyHead : HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) stage:=
    hm.move_data (by rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  have readyCall : CallSource D z stage:=call.move (fun _ _=>rfl) (by rfl) (fun _ _=>rfl)
  obtain ⟨steps,c,compactRun,hc,bill,rec,cs,hs,pSpan,hSpan,pv2,hv⟩:=
    compact_current_rank stage rfl readyCall readyHead pairspan split last.ge
      (by change out.indices 180013≤a.indices 113707;rw [oldDir,query];omega)
      (by change out.indices 31≤a.indices 113707;rw [query];exact baseAddr)
      (by intro side;change a.indices (trianglePort side)+_≤a.indices 113707
          rw [hp _ (by cases side <;> decide),query];have d0:=(dense side).2;omega)
      _ pair heads
  let f:=relocateState (sourcesForCompleteAtlas sch).length c
  have front:c.indices 31=addr+2*p.n+compactWords p.n r l:=by
    have e:=rec.frontier;change c.indices 31=a.indices 113707+2*p.n+compactWords p.n r l at e;rwa [query] at e
  have cap:=original_rank_compact_front (count_le_dimension levels) size rk lk addrb front
  have keep(x:ℕ)(hx:x<out.indices 31):c.memory x=a.memory x:=rec.before x (by change x<a.indices 113707+2*p.n;rw [query];omega)
  have all(i:ℕ)(hi:i∈persistentHeadPorts++sourceAndDirectoryPorts++[113707]) : c.indices i=a.indices i:=by
    have H:∀j∈persistentHeadPorts++sourceAndDirectoryPorts++[113707],20≤j ∧ j≠31 ∧ j∉scratchPorts ∧ j∉compactFields.map Prod.fst:=by decide +kernel
    obtain ⟨p0,p1,p2,p3⟩:=H i hi
    exact rec.ports i p0 p1 p2 p3
  have pre(i:ℕ)(hi:i∈sourceAndDirectoryPorts):c.indices i=a.indices i:=all i (by simp [hi])
  have largeReg(i:ℕ)(hi:i∈sourceAndDirectoryPorts) : 9 ≤ i := by
    have S:∀j∈sourceAndDirectoryPorts,9≤j:=by decide +kernel
    exact S i hi
  have csf:CallSource D z f:=cs.move (fun _ _=>rfl) (by rfl) (fun _ _=>rfl)
  have hsf:HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) f:=
    hs.move_data (by rfl) (fun _ _=>rfl) (fun _ _=>rfl)
  refine ⟨u,v,h,t,steps,r,l,hr,hl,addr,out,f,ent,D,z,pick,live,execute_sequence _ _ _ _ _ _ _ run halt compactRun,
    halted_sequence _ _ _ hc,pu,pv,ad,ph,abi,pt,bill,front,cap,rp,rk,lp,lk,db,dx,dw,dv,dh,sources,tail,oldtop,baseAddr,
    fun x hx=>(keep x hx).trans (words x hx),csf,hsf,pSpan,hSpan,pv2,hv,(all _ (by simp)).trans query,?_,?_,?_,?_,?_,inj,near,cl,apart⟩
  · intro x lo hi outside;exact (keep x (hi.trans_le oldtop)).trans (mask x lo hi outside)
  · intro i hi;exact (all i (by simp [hi])).trans (hp i hi)
  · intro i hi;exact ⟨(pre i hi).trans (ports i hi).1,(rec.reals i (largeReg i hi)).trans (ports i hi).2⟩
  · intro i hi;have isin:i∈sourceAndDirectoryPorts:=by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> decide
    exact (pre i isin).trans (outPorts i hi)
  · intro x hi e h2;exact (keep x (hi.trans_le oldtop)).trans (frame x hi e h2)
end NLARootBatch.ReferenceStarter
end
