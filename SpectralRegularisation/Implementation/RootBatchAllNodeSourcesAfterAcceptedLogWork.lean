module

public import SpectralRegularisation.Implementation.RootBatchReadyRootInputFromAcceptedLogWork
public import SpectralRegularisation.Implementation.RootBatchCertifiedRootsAndHeadsAfterGroupRefreshWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3200000
namespace NLARootBatch.ReferenceStarter
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.ReferenceTransport NLARootBatch.ReferencePrecision
 NLARootBatch.PrecisionGroups NLARootBatch.MomentConstruction NLAIndividualReferenceSelector NLARootIndividualReference NLARootLocalStagePotential
 NLARootBatch.OccupiedGroups NLARootBatch.GroupDriver NLAResolventTrueVectors NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.FinalQ NLARootBatch.FactoredPerturbation
open scoped Matrix.Norms.L2Operator
open NLARootBatch.ExactHead NLARootBatch.TriangularPreparation
open NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ExactHead
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy
def actualRankSources {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram currentGroupsAndSource (rootsAndHeads sch)
theorem actual_rank_sources {qm wm:ℕ}(sch:NLAFixedRankMatrix.Scheme qm wm)(hq:2≤qm) {p:Parameters}{A base:CMatrix p.n}{j k G K d:ℕ}{ref ready sel s:MachineState}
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
      execute (actualRankSources sch) (u+1+v+1+(h+1+t)) s=some (relocateState currentGroupsAndSource.length (relocateState growingRoot.length f)) ∧
      Halted (actualRankSources sch) (relocateState currentGroupsAndSource.length (relocateState growingRoot.length f)) ∧
      u≤10000*(p.n+1)*(k+2)^2+15 ∧ v≤12*p.n*(r+l)+64+8000013*p.n*(p.L+1)*(k+2)^2+7*retainedGroupKeys.length ∧
      addr=arena.R+2*p.n*(k+1)+146*(p.n+1) ∧ (h:ℝ)≤(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {ent with pc:=0} ∧
      t≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 qm wm p.n r d hr+wholeClock 32 qm wm p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=B ∧ D.X₀=X ∧ D.W₀=W ∧ D.eigenvals=vals ∧ D.H=H p ∧
      ReachedGroupSources (p:=p) D finish ready out ∧ (∀side,tailAddress side out+21≤out.indices 183049) ∧
      s.indices 31≤out.indices 31 ∧ out.indices 31≤f.indices 31 ∧ (∀x,x<out.indices 31 → f.memory x=out.memory x) ∧
      CallSource D z f ∧ HeadMemory D z pick lv (fun side=>if side then V else R) d (out.indices 180013) (out.indices 31) f ∧
      f.indices 140017+2*p.n≤f.indices 187480 ∧ f.indices 187480+p.n≤f.indices 187481 ∧ f.indices 31=f.indices 187481+p.n ∧
      (∀i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀side i,f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv (fun x=>if x then V else R) ds side i) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro X W vals seed B lv levels start finish norm disc poles fact head dirs xl wl zl nf sf df af dense
  obtain ⟨u,v,r,l,b,D,run,hb,pu,pv,rp,rk,lp,lk,db,dx,dw,dl,dh,groups,_,tail,grow,scene,view,_⟩:=
    groups_and_root_inputs_from_accepted_log obs flag pc book bases size fuel within limit Q R U V q raw
      (by linarith only [norm]) disc poles fact head dirs xl wl zl nf sf df af dense
  obtain ⟨h,t,hr,hl,addr,f,ent,E,z,pick,hRun,hStop,adr,cost,rate,eb,ex,ew,el,eh,forE,call,table,sep,split,front,part,heads,prior,inj,near,cl,apart⟩:=
    certified_roots_and_heads_of_groups sch hq obs flag D ds scene groups dx dw dl dh (by rw [db];exact norm) view
  have reset:({relocateState sourceAndSave.length b with pc:=0}:MachineState)={b with pc:=0}:=rfl
  rw [←reset] at hRun
  exact ⟨u,v,h,t,r,l,hr,hl,addr,b,f,ent,E,z,pick,scene.ref.logLive,
    execute_sequence _ _ _ _ _ _ _ run hb hRun,halted_sequence _ _ _ hStop,pu,pv,adr,cost,rate,
    rp,rk,lp,lk,eb.trans db,ex.trans dx,ew.trans dw,el.trans dl,eh.trans dh,forE,tail,grow,table.bound,prior,call,table,
    sep,split,front,part,heads,inj,near,cl,apart⟩
end NLARootBatch.ReferenceStarter
end
