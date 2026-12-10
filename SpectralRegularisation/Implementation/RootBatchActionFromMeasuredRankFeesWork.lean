module

public import SpectralRegularisation.Implementation.RootAssemblyOrdinaryMixedActionsWork
public import SpectralRegularisation.Implementation.RootBatchRankExitSequenceWork
public import SpectralRegularisation.Implementation.RootBatchPricedPhysicalRankLoopWork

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
open NLARootBatch.ActualTrial
open NLARootGeneralGenerator NLARootBatch.PricedIteration NLARootBatch.FactoredPerturbation NLARootBatch.Iterate NLARootBatch.ActualTrial NLARootTerminalCompact NLARootBatch.MixedReference
def measuredBatchProgram (start score update finish:Program):Program:=
  sequenceProgram start (sequenceProgram (sequenceProgram score (Iterate.code (sequenceProgram update score))) finish)

theorem measured_batch_action (start score update finish:Program){p:Parameters}{A base:CMatrix p.n}(digits R F:ℕ)
    (nR:10≤R)(RF:R+10≤F)(k1:1≤paperK p.n)
    (setup:∀j s,IndividualCheckpoint p A base j s → Layout p.n s → s.indices 114016=2 →
      ∃ (b:ObservedBatch p A base j s) (u:ℕ) (f:MachineState),execute start u {s with pc:=0}=some f ∧ Halted start f ∧ b.Entry 0 f ∧
        u≤F ∧ u≤paperK p.n*R ∧
        (∀i a,b.Entry i a → a.pc=0 → i≤paperK p.n →
          ∃v g,execute score v a=some g ∧ Halted score g ∧ Nonempty (b.Scored i g) ∧ Nat.clog 2 (g.indices 31+1)≤digits ∧ v≤R) ∧
        (∀i a,b.Scored i a → Nat.clog 2 (a.indices 31+1)≤digits → i<paperK p.n → a.indices 107700<a.indices 114013 →
          ∃v g,execute update v {a with pc:=0}=some g ∧ Halted update g ∧ b.Entry (i+1) g ∧ v≤R) ∧
        (∀i a,b.Scored i a → i≤paperK p.n → (i=paperK p.n ∨ a.indices 114013≤a.indices 107700) →
          ∃v g,execute finish v {a with pc:=0}=some g ∧ Halted finish g ∧ exitOutcome p A base j i s g ∧
              (i=paperK p.n → v≤paperK p.n*R) ∧ (i<paperK p.n → v≤F))):
    BatchAction (measuredBatchProgram start score update finish) p A base (5*R:ℕ) (4*F:ℕ):=by
  intro j s cp lay flag
  obtain ⟨cp0,lay0⟩:=frame_individual_checkpoint cp lay 0
  obtain ⟨b,u,f,head,hf,entry,cheap,amort,scan,sign,ret⟩:=setup j (frame s 0) cp0 lay0 flag
  obtain ⟨i,v,g,hi,loop,hg,⟨marked⟩,dg,stop,time⟩:=priced_measured_loop b score update R R digits scan sign
    {f with pc:=0} (entry.at_pc 0) rfl
  obtain ⟨w,z,exit,hz,out,full,frozen⟩:=ret i g marked hi stop
  obtain ⟨last,run,halt,done⟩:=join_rank_prefix_and_exit start (sequenceProgram score (Iterate.code (sequenceProgram update score))) finish
    head hf loop hg exit hz out
  refine ⟨u+1+(v+1+w),last,run,halt,?_⟩
  rcases done with ⟨eq,newCp,newLayout,gain⟩|⟨lt,payload,code,gain⟩
  · have j1 : 1 ≤ i := by omega
    have r0:R ≤ i*R:=by simpa only [one_mul] using Nat.mul_le_mul_right R j1
    have iR:10*i ≤ i*R:=by simpa only [Nat.mul_comm 10 i] using Nat.mul_le_mul_left i nR
    have w0:=full eq
    rw [←eq] at amort w0
    have bill:u+1+(v+1+w)+6≤2*i*(5*R):=by
      ring_nf at time ⊢
      have flip:=Nat.mul_comm i R
      omega
    exact Or.inl ⟨i,j1,⟨j+i+2,newCp,newLayout⟩,gain,by exact_mod_cast bill⟩
  · have w0:=frozen lt
    have iR:10*i ≤ i*R:=by simpa only [Nat.mul_comm 10 i] using Nat.mul_le_mul_left i nR
    have bill:u+1+(v+1+w)+6≤4*F+i*(5*R):=by
      ring_nf at time ⊢
      have flip:=Nat.mul_comm i R
      omega
    exact Or.inr ⟨i,payload,code,gain,by exact_mod_cast bill⟩
end NLARootBatch.Gather
end
