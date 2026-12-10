module

public import SpectralRegularisation.Implementation.RootBatchActualStarterHeadRadiusWork
public import SpectralRegularisation.Implementation.RootBatchExecutedStoredHistoryHeadsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 35000
namespace NLARootBatch.Log.Pack
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootBatch.Log NLARootBatch.ReferenceStarter
  NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.ReferenceTransport NLARootTerminalContinuation
open NLARootRecurrentSelector NLARootBatch.MomentConstruction NLARootBatch.MomentGeometry NLARootBatch.ExactHead
  NLARootBatch.ReferencePrecision NLARootBatch.PrecisionGroups NLAIndividualReferenceSelector NLARootMixedQR
  NLARootBatch.GroupDriver NLARootBatch.OccupiedGroups NLARootBatch.FinalQ NLARootBatch.TriangularPreparation NLARootGeneralCandidate NLARootBatch.Gather NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence NLARootBatch.Log NLAFFTClientReferenceCauchyPencilCharpolyValues NLARootLocalStagePotential NLAResolventTrueVectors NLARootIndividualReference NLARootBatch.Pairing NLARootBatch.Gather NLARootGeneralCandidate NLARootBatch.ReferenceTransport NLARootBatch.FactoredPerturbation NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseCanonicalData
open NLARootBatch.ExactHead NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector NLAResolventVectorAccuracy
open NLAFFTClientCauchyDenseTailData
open scoped Matrix.Norms.L2Operator
open NLAFFTClientCauchyDenseTailData NLAResolventVectorAccuracy
open scoped Matrix.Norms.L2Operator
def originalHistoryHeads {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w):=sequenceProgram (originalLogAndGrams sch) (executedHistoryHeads sch)
theorem first_measured_head_call {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q){p:Parameters}{A base:CMatrix p.n}{j:ℕ}{s:MachineState}
    (cp:IndividualCheckpoint p A base j s)(flag:s.indices 114016=2):
    ∃(t v u e b c r l hr hl bank G addr:ℕ)(a ready sel cache rootEntry f:MachineState)(R V:CMatrix p.n)
      (D:SourceData p.n r l)(z:Fin p.n→ℂ)(pick:Selected D z),
      let lv:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
      let d:=highCount (orderedLevel lv) (spatialCutoff p.n)
      let prec:=momentPrecision (spatialCutoff p.n) p.n
      let final:=relocateState (originalLogAndGrams sch).length (relocateState sourceAndSave.length (relocateState growingRoot.length f))
      ∃ (ds:d≤p.n)(pre:recordBase p.n bank 1≤G),
      execute (originalHistoryHeads sch) ((t+1+v+1+u)+1+(e+1+(b+1+c))) {s with pc:=0}=some final ∧ Halted (originalHistoryHeads sch) final ∧
      e≤10000*(p.n+1)*2^2+15 ∧ G≤cache.indices 31+500*(p.n+1)*2 ∧ addr≤cache.indices 31+1000*(p.n+1)*2 ∧
      (b:ℝ)≤(18+1+(factorsClock (arenaOf p.n 1 bank G pre)+11)+3+12:ℕ)+NLARootAdoptionRoot.timeBudget {rootEntry with pc:=0} ∧
      c≤fastCofactorClock p.n r l addr+jetTariff p.n r l+p.n*queryTariff r l+21*(p.n*r+r+1)+21*(r*p.n+p.n+1)+
        wholeClock 32 q w p.n r d hr+wholeClock 32 q w p.n l d hl+operandBill p.n r d p.L+operandBill p.n l d p.L+78 ∧
      t≤(NLARootOldPoleOuterProduct.coefficient q w+3000)*(p.n+1)^2+36*p.n+134 ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(2048*p.n*p.L+3)) ∧
      u≤161625000*p.n^2*p.L+140*(p.n+1)^2+sideCost p.n p.L 1+sideCost p.n p.L 1+
        observedGramClock p.n (groupCount (orderedLevel lv)) d (spatialCutoff p.n)+21+integerBankClock p.n d prec ∧
      r=1 ∧ l=1 ∧ RoundObservation p A base j a ready sel ∧ sel.indices 114016=2 ∧
      D.B=logMatrix (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) 0 bank cache.memory ∧
      D.X₀=physicalX p.n a ∧ D.W₀=physicalW p.n a ∧ D.eigenvals=physicalValues p.n a ∧ D.H=H p ∧
      (∀ side,IntegerGramBank p.n d prec (extendR (if side then V else R)) (cache.indices (mantissaPort side)) cache) ∧
      (∀x,x<cache.indices 31 → f.memory x=cache.memory x) ∧ CallSource D z f ∧ HeadMemory D z pick lv (fun side=>if side then V else R) d (cache.indices 180013) G f ∧
      (∀ i:Fin p.n,NLAPolynomialDegree.readComplex f.memory (f.indices 140017) i.val=sourcePairing D (z i) (pick.rc i) (pick.lr i)) ∧
      (∀ (side:Bool)(i:Fin p.n),f.memory (f.indices (leasedSlot side)+i.val)=selectedHeadValue D z pick lv (fun side=>if side then V else R) ds side i) ∧
      Function.Injective z ∧ (∀i,‖z i-D.μ i‖≤eta p*D.H⁻¹^(100*p.n)) ∧ (∀i j,z i≠D.eigenvals j):=by
  obtain ⟨t,v,u,G,a,ready,sel,cache,D,Q,R,U,V,first,h0,tc,vc,uc,obs,fl,_,book,_,_,dx,dw,dp,_,mat,lower,dist,big,_,_,grams,head,_,_,_,_,ds⟩:=
    initial_recurrent_reference_banks sch hq cp flag
  let x:MachineState:={cache with pc:=0}
  have L:LoggedReference p 0 G (physicalX p.n a) (physicalW p.n a) (physicalValues p.n a) x:=book.progress le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  have F:=head.move (b:=x) le_rfl (fun _ _=>rfl) (fun _ _=>rfl)
  rw [dx,dw,dp] at F
  have rad:=starter_has_head_radius cp D.B dist
  have floors:∀i,((2:ℝ)^(starterEvaluationBits p+0*(60*p.L)))⁻¹≤‖D.B.charpoly.eval (physicalValues p.n a i)‖:=by simpa [dp] using lower
  have nonneg:=norm_nonneg D.B.charpoly.discr
  have df:G0 p≤‖D.B.charpoly.discr‖:=by linarith only [big,nonneg]
  rw [mat] at rad df floors
  obtain ⟨e,b,c,r,l,hr,hl,g,addr,f,ent,E,z,pick,live,run,hf,ecap,gcap,_,adcap,bc,cc,rp,rk,lp,lk,mx,ex,ew,ev,eh,call,bookFinal,_,_,_,pair,heads,mem,inj,close,_,apart⟩:=
    resumed_heads_and_pairing_from_accepted_records sch hq obs fl x rfl L (by have:=p.order;omega) (Nat.zero_le _) ds F rad df floors
  have run':execute (executedHistoryHeads sch) (e+1+(b+1+c)) {(relocateState (rescanCurrentLog sch).length cache) with pc:=0}=some (relocateState sourceAndSave.length (relocateState growingRoot.length f)):=run
  exact ⟨t,v,u,e,b,c,r,l,hr,hl,G,g,addr,a,ready,sel,cache,ent,f,R,V,E,z,pick,ds,live,execute_sequence _ _ _ _ _ _ _ first h0 run',halted_sequence _ _ _ hf,ecap,gcap,adcap,bc,cc,tc,vc,uc,
    by omega,by omega,obs,fl,mx,ex,ew,ev,eh,grams,mem,call,bookFinal,pair,heads,inj,close,apart⟩
end NLARootBatch.Log.Pack
end
