module

public import SpectralRegularisation.Implementation.RootBatchCountAndAllHighUpdatesWork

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
theorem exit_outcome_at_pc {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{s f:MachineState}
  (out:exitOutcome p A base j k s f)(pc:ℕ):exitOutcome p A base j k s {f with pc:=pc}:=by
  rcases out with ⟨eq,ok,lay,gain⟩|⟨lt,freeze,marker,gain⟩
  · have h:=keep_checkpoint_pc ok lay pc
    exact Or.inl ⟨eq,h.1,h.2,gain⟩
  · exact Or.inr ⟨lt,preserve_frozen_pc freeze pc,marker,gain⟩

theorem join_rank_prefix_and_exit (first second third:Program){s initial a b f:MachineState}{t u v k j:ℕ}{p:Parameters}{A base:CMatrix p.n}
    (go1:execute first t s=some a)(h1:Halted first a)
    (go2:execute second u {a with pc:=0}=some b)(h2:Halted second b)
    (go3:execute third v {b with pc:=0}=some f)(h3:Halted third f)(out:exitOutcome p A base j k initial f):
    ∃g,execute (sequenceProgram first (sequenceProgram second third)) (t+1+(u+1+v)) s=some g ∧
      Halted (sequenceProgram first (sequenceProgram second third)) g ∧ exitOutcome p A base j k initial g:=by
  have two:=execute_sequence second third _ _ _ _ _ go2 h2 go3
  have halted2:=halted_sequence second third _ h3
  exact ⟨_,execute_sequence first (sequenceProgram second third) _ _ _ _ _ go1 h1 two,
    halted_sequence first (sequenceProgram second third) _ halted2,exit_outcome_at_pc out _⟩
end NLARootBatch.Gather
end
