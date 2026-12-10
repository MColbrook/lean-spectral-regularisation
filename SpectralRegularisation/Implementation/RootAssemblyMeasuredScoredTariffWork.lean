module

public import SpectralRegularisation.Implementation.RootAssemblyMeasuredCompleteCommitScalarWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredPanelLogWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredCommitGuardClockWork
public import SpectralRegularisation.Implementation.RootAssemblyMeasuredWholeSignedStepWork
public import SpectralRegularisation.Implementation.RootBatchAcceptedPanelPhaseClockWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankCommitWork
public import SpectralRegularisation.Implementation.RootBatchRankWitnessesWork
public import SpectralRegularisation.Implementation.RootBatchRankCommittedLibraryWork
public import SpectralRegularisation.Implementation.RootBatchCompleteRankMeasuredCommitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 21000
namespace NLARootBatch.Gather
open Matrix WithLp DeterministicSpectralRegularisation NLARootGeneralCandidate NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLASpectralBounds NLAPolynomialProjectorBounds NLARootLocalStagePotential NLARootBatch.Packed
  NLAMatrixVectorNormBridge NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootBatch.ReferencePrecision NLAIndividualReferenceSelector
  NLARootBatch.Log NLARootBatch.Log.Pack NLARootBatch.Proxy NLAExternalUniformMatrixBackend NLAFFTClientReferenceCauchyPencilPairProgram
  NLARootBatch.ReferenceTransport NLARootBatch.ReferenceStarter NLARootBatch.FinalQ
open scoped Matrix.Norms.L2Operator

open NLARootBatch.Log.Correction
open NLARootBatch.ActualTrial
open NLARootBatch.LocalTarget

theorem price_scored_commit_witness {p:Parameters}{A base:CMatrix p.n}{j k c:ℕ}{initial a:MachineState}
    (backend:UniformBackend)(b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (r:b.Scored k a)(within:k<paperK p.n)(enough:a.indices 107700<a.indices 114013)
    (digits:Nat.clog 2 (a.indices 31+1)≤c*(p.L+1)) :
    let m:=paperM p.n p.depth
    let F:=measuredPanelTop (a.indices 31) p.n m r.r r.l
    let program:=resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)
    (∃ (t:ℕ) (f:MachineState),execute program t {a with pc:=0}=some f ∧ Halted program f ∧
        (t:ℝ)≤((remainingSignedTariff p m r.r r.l k+selectedSignedPanelClock p.n p.L m r.r r.l F:ℕ):ℝ)+
         acceptedSignedConstant backend*(p.n:ℝ)^(1+545/576:ℝ)*((p.L:ℝ)+1)^4) →
    ∃ (t:ℕ) (f:MachineState),execute program t {a with pc:=0}=some f ∧ Halted program f ∧ b.Entry (k+1) f ∧
      (t:ℝ)≤fullSignedCommitConstant backend c*((p.n:ℝ)^(1+545/576:ℝ)+(p.n:ℝ)*m)*(p.L:ℝ)^11:=by
  intro m F program h
  obtain ⟨t,f,exec,halt,fee⟩:=h
  have K:paperK p.n≤p.n:=NLARootPhaseParameters.phaseK_upper _ (by have:=p.order;omega)
  have lim:k+1≤p.n:=(Nat.succ_le_of_lt within).trans K
  have rm:=r.nr.2.trans lim
  have lm:=r.nl.2.trans lim
  have mn:m≤p.n:=(paperM_bounds p).2
  have meter:=measured_panel_top_digits p (a.indices 31) m r.r r.l c mn rm lm digits
  have clock:=full_signed_commit_scalar backend p m r.r r.l k F c mn rm lm
    (r.nr.2.trans (Nat.add_le_add_right within.le 1)) (r.nl.2.trans (Nat.add_le_add_right within.le 1)) within.le meter
  obtain ⟨old,last,oe,oh,next⟩:=commit_scored_rank backend b cp fast r within enough
  change execute program old {a with pc:=0}=some last at oe
  change Halted program last at oh
  obtain ⟨_,eq⟩:=execute_halted_trace_unique program _ _ _ _ _ exec oe halt oh
  exact ⟨t,f,exec,halt,eq.symm ▸ next,fee.trans clock⟩
end NLARootBatch.Gather
end
