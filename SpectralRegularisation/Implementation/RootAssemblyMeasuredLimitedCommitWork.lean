module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredWholeSignedStepWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedPanelPhaseClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredRemainingCommitCostWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredCommitGuardClockWork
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
open NLARootBatch.Log.Correction
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Proxy NLAExternalUniformMatrixBackend NLAFFTClientReferenceCauchyPencilPairProgram
  NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter NLARootBatch.FinalQ
open scoped Matrix.Norms.L2Operator

theorem limited_measured_commit_clock {p:Parameters} {A current:CMatrix p.n} {j r l G width B k:ℕ}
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
∃ (ticks:ℕ) (f:MachineState),
   execute (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) ticks {measured with pc:=0}=some f ∧
   Halted (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) f ∧
   (ticks:ℝ)≤((remainingSignedTariff p m r l k+selectedSignedPanelClock p.n p.L m r l (measuredPanelTop (measured.indices 31) p.n m r l):ℕ):ℝ)+
       NLARootBatch.LocalTarget.acceptedSignedConstant backend*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^4:=by
  intro X W level base E0 B0 m cache ledger planes mesh poles digitBound accurate reserved proxyBound disc floor
  obtain ⟨initT,rs,setup,Ab,degree,prep,w,v,t,u,addr,inputs,post,c,phase,ex,hf,addrEq,ib,rb,sb,_,bw,bv,bt,bu,_,_,_,pb,_⟩:=
    signed_step_with_complete_choice_rate (p:=p) (B:=B) (k:=k) obs flag D values Xeq Weq groups ends z pick near inj H mat lev source raw span old ports size fast rad
      backend E frozen digits score count enough headers cache ledger planes mesh poles digitBound accurate reserved proxyBound disc floor
  obtain ⟨f,run,done⟩:=commit_run_at_measured_time (body:=postCountSignedStep backend) (a:=measured) (b:=post) ex hf
  let F:=measuredPanelTop (measured.indices 31) p.n m r l
  have eqF:addr=F:=addrEq
  subst addr
  change rs≤selectedSignedPanelClock p.n p.L m r l F at rb
  refine ⟨_,f,run,done,?_⟩
  let tt:=initT+1+(rs+1+(1+1+(setup+1+(prep+1+(w+1+(v+1+(t+1+u)))))))+measuredCommitExtra
  have paid:tt≤remainingSignedTariff p m r l k+selectedSignedPanelClock p.n p.L m r l F+t:=by
    change initT≤17*p.n+57*m+m*(11600*p.L+95*(r+l))+339 at ib
    unfold remainingSignedTariff tt
    omega
  have rc: (tt:ℝ)≤((remainingSignedTariff p m r l k+selectedSignedPanelClock p.n p.L m r l F:ℕ):ℝ)+(t:ℝ):=by exact_mod_cast paid
  exact rc.trans (add_le_add_right bt _)
end NLARootBatch.Gather
end
