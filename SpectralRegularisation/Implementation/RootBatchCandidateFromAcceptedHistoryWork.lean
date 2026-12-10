module

public import SpectralRegularisation.Implementation.RootBatchOrdinaryGrowingSourceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ReferenceTransport NLARootBatch.FactoredPerturbation NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open scoped Matrix.Norms.L2Operator
def actualRecordedCandidates:=sequenceProgram sourceAndSave growingCandidates
theorem candidates_from_accepted_history {p:Parameters}{A base:CMatrix p.n}{j k bank:ℕ}{ref ready sel:MachineState}
    (obs:RoundObservation p A base j ref ready sel)(flag:sel.indices 114016=2)(a:MachineState)(pc:a.pc=0)
    (h:LoggedReference p k bank (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) a)(short:k+1≤p.n)(fuel:k≤T p):
    let M:=logMatrix (physicalX p.n ref) (physicalW p.n ref) (physicalValues p.n ref) k bank a.memory
    ‖M‖≤2 → G0 p≤‖M.charpoly.discr‖ → (∀ i,((2:ℝ)^(NLARootBatch.ReferenceStarter.starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖M.charpoly.eval (physicalValues p.n ref i)‖) →
    ∃(t r l:ℕ)(f prep entry:MachineState)(D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z)(allocated:recordBase p.n bank (k+1)≤prep.indices 31),
      let arena:=arenaOf _ _ _ _ allocated
      execute actualRecordedCandidates t a=some f ∧ Halted actualRecordedCandidates f ∧
      (t:ℝ)≤(10000*(p.n+1)*(k+2)^2+16:ℕ)+(18+1+(factorsClock arena+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {entry with pc:=0}+
        (fastCofactorClock p.n r l (arena.R+2*p.n*(k+1)+146*(p.n+1)):ℝ)+5 ∧
      0<r ∧ r≤k+1 ∧ 0<l ∧ l≤k+1 ∧ D.B=M ∧ D.X₀=physicalX p.n ref ∧ D.W₀=physicalW p.n ref ∧
      D.eigenvals=physicalValues p.n ref ∧ D.H=H p ∧ CallSource D z f ∧ AbsoluteAdjugateSources D z pick f ∧
      a.indices 31≤f.indices 31 ∧ (∀x,x<a.indices 31 → f.memory x=a.memory x) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*(D.H⁻¹)^(100*p.n)) ∧ (∀i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) ∧ ∀i j,z i≠D.eigenvals j:=by
  intro M norm discr floors
  obtain ⟨u,r,l,b,D,exe,done,time,rpos,rsize,lpos,lsize,db,dx,dw,dl,dh,scene,gr,pre⟩:=ordinary_growing_source obs flag a pc h short fuel norm discr floors
  let c:={b with pc:=0}
  have matrix:D.B=D.X₀*(diagonal D.eigenvals+∑ i:Fin (k+1),coord (ledgerTerms (storedTerm p.n bank b.memory) (recordBase p.n bank 1) k b.memory i))*D.W₀:=by
    rw [scene.mat];exact ledger_coords _ _ _ _ _ _ _
  obtain ⟨v,f,entry,E,z,pick,run,hf,price,eb,ex,ew,el,eq,ef,es,eh,src,cof,grow,keep,inj,fine,near,away⟩:=growing_roots_and_candidates c rfl D
    scene.ref.dim scene.ref.count scene.ref.records scene.ref.precision dh scene.ref.logLive scene.ref.nodeLive scene.ref.xLive scene.ref.yLive
    scene.ref.XLive scene.ref.WLive scene.ref.xview scene.ref.wview scene.ref.nodes matrix D.inverse D.matrixNorm D.referenceNorm scene.ref.n0 scene.ranks.1 scene.ranks.2
    ⟨scene.stored.nodes,scene.stored.q,scene.stored.f,scene.stored.leftFactor,scene.stored.x,scene.stored.w⟩ scene.live
  refine ⟨_,r,l,_,c,entry,E,z,pick,scene.ref.logLive,execute_sequence sourceAndSave growingCandidates _ _ _ _ _ exe done run,halted_sequence _ _ _ hf,?_,
    rpos,rsize,lpos,lsize,eb.trans db,ex.trans dx,ew.trans dw,el.trans dl,eh.trans dh,relocateCallSource src _,relocateAdjSources cof _,
    gr.trans grow,fun x hx=>(keep x (lt_of_lt_of_le hx gr)).trans (pre x hx),inj,fine,near,away⟩
  have ui:u+1≤10000*(p.n+1)*(k+2)^2+16:=by omega
  have uc:((u+1:ℕ):ℝ)≤((10000*(p.n+1)*(k+2)^2+16:ℕ):ℝ):=by exact_mod_cast ui
  change ((u+1+v:ℕ):ℝ)≤_
  rw [Nat.cast_add]
  exact (add_le_add uc price).trans_eq (by ring)
end NLARootBatch.Log.Pack
end
