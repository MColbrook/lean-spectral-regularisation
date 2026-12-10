module

public import SpectralRegularisation.Implementation.RootBatchCompleteRankCountPortFrameWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedHistoryAtWorkspaceAnchorWork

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

open NLARootBatch.Log.Correction
theorem commit_on_complete_measurement {p:Parameters} {A current:CMatrix p.n} {j r l G width B k:ℕ}
    {ref ready sel out a measured:MachineState} (obs:RoundObservation p A current j ref ready sel) (flag:sel.indices 114016=2)
    (D:SourceData p.n r l) (values:D.eigenvals=physicalValues p.n ref) (Xeq:D.X₀=physicalX p.n ref) (Weq:D.W₀=physicalW p.n ref)
    (groups:ReachedGroupSources (p:=p) D G ready out) (ends:∀ side,tailAddress side out+21≤out.indices 183049)
    (z:Fin p.n→ℂ) (pick:Selected D z) (near:∀ i,‖z i-D.μ i‖≤D.H⁻¹^(60*p.n))
    (H:D.H≤(2:ℝ)^targetEnvelope p.n p.L)
    (lev:a.indices 91010=p.L) (source:RealMomentSource D z pick width a) (raw:AbsoluteAdjugateSources D z pick a)
    (span:out.indices 31≤a.indices 31) (old:∀ w,w<out.indices 31 → a.memory w=out.memory w)
    (ports:∀ t,t∈[183040,183041,180012] → a.indices t=out.indices t)
    (size:a.indices 107700=paperM p.n p.depth) (fast:accelerated p) (rad:a.registers 106180=p.radius)
    {initial:MachineState}(cp:IndividualCheckpoint p A current j initial)(start:Point p.n)(within:k<paperK p.n)
    (same:start.E=physicalE p.n initial)(first:frob (start.B-physicalB p.n initial)≤eta p)
    (retained:(1-1/(500*(p.n:ℝ)^3))*‖(physicalB p.n initial).charpoly.discr‖≤‖start.B.charpoly.discr‖)
    (backend:UniformBackend) (E:CMatrix p.n) (frozen:ℕ) (digits:Bool→ℕ→ℕ→ℤ)
    (window:recordBase p.n B (k+2)≤measured.indices 194050)
    (xWindow:a.indices 130803+2*p.n≤measured.indices 194050)(yWindow:a.indices 130804+2*p.n≤measured.indices 194050)
    (score:Fin p.n→ℝ)(count:TargetCountWords D z pick width a measured score)
    (enough:measured.indices 107700≤measured.indices 114013)
    (kept:∀i∈fullMeasurePorts,measured.indices i=a.indices i ∧ measured.registers i=a.registers i):
    let X:=physicalX p.n ref
    let W:=physicalW p.n ref
    let level:=fun i:Fin p.n=>recordLevel p.L (weight ready i)
    let base:=recordBase p.n B 1
    let E0:=proxyMatrix E base k a.memory
    let m:=a.indices 107700
    LoggedReference p k B X W D.eigenvals a → BasesBeforeLog p.n B a → recordBase p.n B (k+2)≤a.indices 31 →
    OriginalReferenceCaches a level X W (physicalValues p.n ref) frozen → StoredPencilEntries p D X W B k a →
    StoredPenaltyPlanes p.n (fieldBits p) (penaltyHeight p:ℤ) digits a → a.registers 131163=penaltyMesh p →
    (∀ i,‖D.eigenvals i‖≤2) → (∀ side,∀ i<p.n,∀ j<p.n,-(penaltyHeight p:ℤ)≤digits side i j ∧ digits side i j≤(penaltyHeight p:ℤ)) →
    (∀ side,∀ i j:Fin p.n,|penaltyMesh p*(digits side i.val j.val:ℝ)-part side (E i j)|≤penaltyMesh p) →
    AcceptedLedger p start ⟨D.B,E0⟩ k D.eigenvals →
∃ (init rs setup Ab degree prep w v t u F:ℕ) (inputs f:MachineState) (c τ:ℂ),
        execute (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) (((init+1+(rs+1+(1+1+(setup+1+(prep+1+(w+1+(v+1+(t+1+u))))))))+7*(continuingPorts.length+(184207::rankCommitPorts).length)+1+2)+10) {measured with pc:=0}=some f ∧
        Halted (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) f ∧
        init≤17*p.n+57*m+m*(11600*p.L+95*(r+l))+339 ∧
        rs≤m*(selectedRowPrice p.n p.L (finalBits p.n) l F+2)+m*(selectedRowPrice p.n p.L (finalBits p.n) r F+2)+3400*p.n*m+16 ∧
        setup≤248000*p.n*p.L+44 ∧ (∃ room : recordBase p.n B (k+1)≤ inputs.indices 31,prep≤18+1+(factorsClock (arenaOf _ _ _ _ room)+11)+3) ∧
        w≤2*(11*p.n+p.n*(7*fieldBits p+27)+29)+k*(16*p.n+37)+16*p.n+60 ∧ v≤clock 32 p.n (k+1)+18 ∧
        (t:ℝ)≤NLADiscriminantPaddedPrefix.gClock backend p.n+NLAFastComputedPhaseRuntime.costBound 7 Ab degree (2*p.n+1) (p.n+1) (p.n+1) p.n p.n+10 ∧
        u≤36*p.n+75 ∧ degree≤2*Ab ∧ (Ab:ℝ)≤2*NLADyadicWeightBudget.coordinateBudget c ∧ f.indices 130802=k+1 ∧
        LogOutside p.n (recordBase p.n base k) (a.indices 31) a f ∧
        f.indices 31=measured.indices 194050 ∧ f.indices 194050=measured.indices 194050 ∧ (∀i∈continuingPorts++rankCommitPorts,i<220000 → i≠31 → i≠194025 → i≠194050 → f.indices i=a.indices i ∧ f.registers i=a.registers i) ∧ LoggedReference p (k+1) B X W D.eigenvals f ∧ BasesBeforeLog p.n B f ∧
        let next:=logMatrix X W D.eigenvals (k+1) B f.memory
        let proxy:=proxyMatrix E base (k+1) f.memory
        PhaseChoice p ⟨D.B,E0⟩ (actualDirection X W inputs) (nominalDirection p.n inputs) Ab c τ ∧
        next=D.B+((p.radius:ℂ)*τ) • actualDirection X W inputs ∧ proxy=E0+((p.radius:ℂ)*τ) • nominalDirection p.n inputs ∧
        AcceptedLedger p start ⟨next,proxy⟩ (k+1) D.eigenvals :=by
  have bound : ∀ i∈rankCommitPorts,i<220000 := by decide +kernel
  have free : 130802∉rankCommitPorts := by decide +kernel
  have clear : 194025∉rankCommitPorts := by decide +kernel
  have header : ∀ i∈iterationMeasurePorts,i∈fullMeasurePorts := by decide +kernel
  have controls : ∀i∈continuingPorts++rankCommitPorts,i≠31 → i∈fullMeasurePorts := by decide +kernel
  exact accepted_history_at_workspace_anchor obs flag D values Xeq Weq groups ends z pick near H lev source raw span old ports size fast rad
    cp start within same first retained backend E frozen digits rankCommitPorts bound free clear window xWindow yWindow score count enough
    (fun i hi=>kept i (header i hi)) (fun i hi ne=>kept i (controls i hi ne))
end NLARootBatch.Gather
end
