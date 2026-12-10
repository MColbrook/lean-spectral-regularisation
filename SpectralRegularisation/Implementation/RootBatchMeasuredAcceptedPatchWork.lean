module

public import SpectralRegularisation.Implementation.RootBatchMeasuredLoggedPhysicalUpdateWork
public import SpectralRegularisation.Implementation.RootBatchPanelAcceptedPatchWork
public import SpectralRegularisation.Implementation.RootBatchActuallyMeasuredSignInputsWork
public import SpectralRegularisation.Implementation.RootBatchSignedPanelsThroughWindowWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredNominalMotionWork
public import SpectralRegularisation.Implementation.RootBatchFrozenMeasuredScoreWordsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 21000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Proxy NLAExternalUniformMatrixBackend NLAFFTClientReferenceCauchyPencilPairProgram
  NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter NLARootBatch.FinalQ
open scoped Matrix.Norms.L2Operator

theorem measured_signed_patch {p:Parameters} {A current:CMatrix p.n} {j r l G width B k:ℕ}
    {ref ready sel out a:MachineState} (obs:RoundObservation p A current j ref ready sel) (flag:sel.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n ref) (Xeq:D.X₀=physicalX p.n ref) (Weq:D.W₀=physicalW p.n ref)
    (groups:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (inj:Function.Injective z)
    (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L) (mat:‖D.B‖≤3/2)
    (pc:a.pc=0) (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick width a) (raw:AbsoluteAdjugateSources D z pick a)
    (span:out.indices 31≤a.indices 31) (old:∀ w,w<out.indices 31 → a.memory w=out.memory w)
    (ports:∀ t,t∈[183040,183041,180012] → a.indices t=out.indices t)
    (size:a.indices 107700=paperM p.n p.depth) (fast:accelerated p) (rad:a.registers 106180=p.radius)
    (backend:UniformBackend) (E:CMatrix p.n) (frozen:ℕ) (digits:Bool→ℕ→ℕ→ℤ):
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let base:=recordBase p.n B 1
    let E0:=proxyMatrix E base k a.memory
    let B0:=X*(Matrix.diagonal D.eigenvals+coord (storedTerm p.n B a.memory))*W
    let m:=a.indices 107700
    OriginalReferenceCaches a level X W (physicalValues p.n ref) frozen → StoredPencilEntries p D X W B k a →
    StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) digits a → a.registers 131163=penaltyMesh p →
    (∀ i,‖D.eigenvals i‖≤2) → (∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤digits side i j ∧ digits side i j≤(penaltyHeight p:ℤ)) →
    (∀ side,∀ i j:Fin p.n,|penaltyMesh p*(digits side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p) →
    recordBase p.n base k+6*p.n+2≤a.indices 31 → frob E0≤p.delta → D.B.charpoly.discr≠0 →
    (∀ i,((2:ℝ)^(starterEvaluationBits p+k*(60*p.L)))⁻¹≤‖D.B.charpoly.eval (D.eigenvals i)‖) →
    ∃ x measured score,execute countedWithTargetNorms x a=some measured ∧ Halted countedWithTargetNorms measured ∧
      FrozenMeasuredScores (p:=p) D score (markedLabels score (M p)).toFinset measured ∧
      (measured.indices 107700≤measured.indices 114013 → ∃ (init rs setup Ab degree prep w v t u F:ℕ) (inputs f:MachineState) (c τ:ℂ),
        execute (measuredSignedStep backend) (init+1+(rs+1+(1+1+(setup+1+(prep+1+(w+1+(v+1+(t+1+u)))))))) a=some f ∧
        Halted (measuredSignedStep backend) f ∧
        init≤2000*(p.n+1)*(width+1)^2+32*p.n+5017*(p.n+1)*(Nat.clog 2 (p.n+1)+1)+57*m+m*(11600*p.L+95*(r+l))+339 ∧
        rs≤m*(selectedRowPrice p.n p.L (finalBits p.n) l F+2)+m*(selectedRowPrice p.n p.L (finalBits p.n) r F+2)+3400*p.n*m+16 ∧
        setup≤248000*p.n*p.L+44 ∧ (∃ room : recordBase p.n B (k+1)≤ inputs.indices 31,prep≤18+1+(factorsClock (arenaOf _ _ _ _ room)+11)+3) ∧
        w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧ v≤clock 32 p.n (k+1)+18 ∧
        (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+NLAFastComputedPhaseRuntime.costBound 7 Ab degree (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
        u≤36*p.n+75 ∧ degree≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c ∧ f.indices 130802=k+1 ∧
        LogOutside p.n (recordBase p.n base k) (a.indices 31) a f ∧
        let next:=currentMatrix B0 X W base (k+1) f.memory
        let proxy:=proxyMatrix E base (k+1) f.memory
        PhaseChoice p ⟨D.B,E0⟩ (actualDirection X W inputs) (nominalDirection p.n inputs) Ab c τ ∧
        next=D.B+((p.radius:ℂ)*τ) • actualDirection X W inputs ∧ proxy=E0+((p.radius:ℂ)*τ) • nominalDirection p.n inputs ∧
        frob ((next-D.B)-(proxy-E0))≤eta p ∧ potential p ⟨next,proxy⟩≥potential p ⟨D.B,E0⟩+(m:ℝ)/25 ∧
        next.charpoly.discr≠0 ∧ ‖next-D.B‖≤2*p.radius ∧ ∀i,((2:ℝ)^(starterEvaluationBits p+(k+1)*(60*p.L)))⁻¹≤‖next.charpoly.eval (D.eigenvals i)‖):=by
  intro X W level base E0 B0 m cache ledger planes mesh poles digitBound accurate reserved proxyBound disc floor
  obtain ⟨x,a0,score,test,halt,count,high⟩:=measured_sign_inputs obs flag D values Xeq Weq groups ends z pick near inj H mat pc lev source raw span old ports
  refine ⟨x,a0,score,test,halt,freeze_measured_scores count rad size,?_⟩
  intro enough
  obtain ⟨init,g,ids,rows,eg,hg,bill,distinct,marked,scene,frame,views⟩:=high enough
  let b:={g with pc:=0}
  have markers:∀ i,4*M p<score (ids i):=fun i=>by simpa only [M,rad] using marked i
  have before:recordBase p.n base k+6*p.n+2≤b.indices 177002:=reserved.trans (scene.src.trans scene.before)
  obtain ⟨rs,setup,Ab,degree,prep,w,v,t,u,sig,inputs,f,c,τ,_,_,run,done,rowsPrice,setupPrice,prepPrice,wPrice,vPrice,tPrice,uPrice,rk,ch,move,pmove,drift,gain,sep,lu,rv,un,vn,patch,dg,amp⟩:=
    panel_signs_with_patch p D E z pick m size ids distinct near score markers (fun i=>(count.scores (ids i)).2.2)
      fast b rfl scene.leftOffset scene.rightOffset scene.leftPanel scene.rightPanel
      (storedTargetScale b true) (storedTargetScale b false) (views.positive true) (views.positive false) views.leftBound views.rightBound
      (rows true) (rows false) (views.panel true) (views.panel false) (fun i=>(views.actual i).2.some) (fun i=>(views.actual i).1.some)
      scene.ordinal scene.one scene.source scene.order scene.before obs flag backend a frozen digits cache ledger planes mesh poles digitBound accurate
      before scene.src scene.old frame.src frame.pencil frame.realWord
  have nom:=nominal_frob_from_signed_pass p X inputs lu un vn
  have progress:=chosen_record_spectral_step (p:=p) X W D.B E0 _ D.eigenvals inputs k Ab c τ ch move disc un vn rv proxyBound nom amp floor sep
  have lc:=views.price true
  have rc:=views.price false
  change rowCostPrefix (rows true) l m≤_ at lc
  change rowCostPrefix (rows false) r m≤_ at rc
  change rs≤rowCostPrefix (rows true) (b.indices 177017) m+rowCostPrefix (rows false) (b.indices 177016) m+_+_ at rowsPrice
  rw [scene.book.leftWidth,scene.book.rightWidth] at rowsPrice
  refine ⟨init,rs,setup,Ab,degree,prep,w,v,t,u,b.indices 177027,inputs,relocateState (guardOriginal measuredSelectedScenes).length f,c,τ,
    execute_sequence _ _ _ _ _ _ _ eg hg run,halted_sequence _ _ _ done,bill,?_,setupPrice,prepPrice,wPrice,vPrice,tPrice,uPrice,dg,amp,rk,patch,ch,move,pmove,drift,gain,progress⟩
  exact rowsPrice.trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add lc rc) _) _)
end NLARootBatch.Gather
end
