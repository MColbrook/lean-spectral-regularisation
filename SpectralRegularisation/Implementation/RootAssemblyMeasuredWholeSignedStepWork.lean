module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredSignedChoicePhaseClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredSignedStepWork
public import SpectralRegularisation.Implementation.RootBatchSignedLogStepFollowingActualCountWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredSignedAmplitudeWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredAcceptedFactorClockWork
public import SpectralRegularisation.Implementation.RootBatchRankSignInputsWithHeapWork
public import SpectralRegularisation.Implementation.RootBatchChosenSignInputsFollowingCountWork
public import SpectralRegularisation.Implementation.RootBatchMeasuredLoggedPhysicalUpdateWork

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

theorem signed_step_with_complete_choice_rate {p:Parameters} {A current:CMatrix p.n} {j r l G width B k:ℕ}
    {ref ready sel out a measured:MachineState} (obs:RoundObservation p A current j ref ready sel) (flag:sel.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n ref) (Xeq:D.X₀=physicalX p.n ref) (Weq:D.W₀=physicalW p.n ref)
    (groups:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n)) (inj:Function.Injective z)
    (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L) (mat:‖D.B‖≤3/2)
    (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick width a) (raw:AbsoluteAdjugateSources D z pick a)
    (span:out.indices 31≤a.indices 31) (old:∀ w,w<out.indices 31 → a.memory w=out.memory w)
    (ports:∀ t,t∈[183040,183041,180012] → a.indices t=out.indices t)
    (size:a.indices 107700=paperM p.n p.depth) (fast:accelerated p) (rad:a.registers 106180=p.radius)
    (backend:UniformBackend) (E:CMatrix p.n) (frozen:ℕ) (digits:Bool→ℕ→ℕ→ℤ)(score:Fin p.n→ℝ)(count:TargetCountWords D z pick width a measured score)
    (enough:measured.indices 107700≤measured.indices 114013)
    (headers:∀i∈NLARootBatch.Log.Correction.iterationMeasurePorts,measured.indices i=a.indices i ∧ measured.registers i=a.registers i):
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
∃ (init rs setup Ab degree prep w v t u F:ℕ) (inputs f:MachineState) (c τ:ℂ),
        execute (postCountSignedStep backend) (init+1+(rs+1+(1+1+(setup+1+(prep+1+(w+1+(v+1+(t+1+u)))))))) {measured with pc:=0}=some f ∧
        Halted (postCountSignedStep backend) f ∧ F=measuredPanelTop (measured.indices 31) p.n m r l ∧
        init≤17*p.n+57*m+m*(11600*p.L+95*(r+l))+339 ∧
        rs≤m*(selectedRowPrice p.n p.L (finalBits p.n) l F+2)+m*(selectedRowPrice p.n p.L (finalBits p.n) r F+2)+3400*p.n*m+16 ∧
        setup≤248000*p.n*p.L+44 ∧ (∃ room : recordBase p.n B (k+1)≤ inputs.indices 31,prep≤18+1+(factorsClock (arenaOf _ _ _ _ room)+11)+3) ∧
        w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧ v≤clock 32 p.n (k+1)+18 ∧
        (t:ℝ)≤NLARootBatch.LocalTarget.acceptedSignedConstant backend*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^4 ∧
        u≤36*p.n+75 ∧ degree≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c ∧ (Ab:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) ∧ prep≤1200*((k+2)^2+p.n*(k+2)) ∧ f.indices 130802=k+1 ∧
        let next:=currentMatrix B0 X W base (k+1) f.memory
        let proxy:=proxyMatrix E base (k+1) f.memory
        PhaseChoice p ⟨D.B,E0⟩ (actualDirection X W inputs) (nominalDirection p.n inputs) Ab c τ ∧
        next=D.B+((p.radius:ℂ)*τ) • actualDirection X W inputs ∧ proxy=E0+((p.radius:ℂ)*τ) • nominalDirection p.n inputs ∧
        frob ((next-D.B)-(proxy-E0))≤eta p ∧ potential p ⟨next,proxy⟩≥potential p ⟨D.B,E0⟩+(m:ℝ)/25 ∧
        next.charpoly.discr≠0 ∧ ‖next-D.B‖≤2*p.radius ∧ ∀i,((2:ℝ)^(starterEvaluationBits p+(k+1)*(60*p.L)))⁻¹≤‖next.charpoly.eval (D.eigenvals i)‖:=by
  intro X W level base E0 B0 m cache ledger planes mesh poles digitBound accurate reserved proxyBound disc floor
  obtain ⟨init,rs,setup,Ab,degree,prep,w,v,t,u,F,inputs,f,c,τ,run,done,heap,bill,rows,setupBill,pack,bw,bv,bt,bu,dg,amp,absAmp,prepCap,rk,ph,move,prox,drift,gain,spectral⟩:=
    signed_step_on_measured_labels_priced obs flag D values Xeq Weq groups ends z pick near inj H mat lev source raw span old ports size fast rad
      backend E frozen digits score count enough headers cache ledger planes mesh poles digitBound accurate reserved proxyBound disc floor
  have actualClock:=NLARootBatch.LocalTarget.accepted_signed_phase_clock backend p absAmp dg
  exact ⟨init,rs,setup,Ab,degree,prep,w,v,t,u,F,inputs,f,c,τ,run,done,heap,bill,rows,setupBill,pack,bw,bv,bt.trans actualClock,bu,dg,amp,absAmp,prepCap,rk,ph,move,prox,drift,gain,spectral⟩
end NLARootBatch.Gather
end
