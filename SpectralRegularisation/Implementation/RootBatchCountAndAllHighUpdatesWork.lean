module

public import SpectralRegularisation.Implementation.RootBatchFiniteMeasuredStopWork
public import SpectralRegularisation.Implementation.RootBatchExecuteScoredRankWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankCommitWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankExitWork
public import SpectralRegularisation.Implementation.RootBatchRankWitnessesAtControlWork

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
def continueMeasuredRank {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(backend:UniformBackend):Program:=
  sequenceProgram (resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)) (originalCountedRank sch)

theorem run_next_scored_rank {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{initial a:MachineState}{q w:ℕ}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)(backend:UniformBackend)
    (b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (r:b.Scored k a)(within:k<paperK p.n)(enough:a.indices 107700<a.indices 114013):
    ∃ t f,execute (continueMeasuredRank sch backend) t {a with pc:=0}=some f ∧
      Halted (continueMeasuredRank sch backend) f ∧ Nonempty (b.Scored (k+1) f):=by
  obtain ⟨u,g,commit,stop,entry⟩:=commit_scored_rank backend b cp fast r within enough
  obtain ⟨v,f,count,hf,⟨next⟩⟩:=ObservedBatch.execute_current_count sch hq b cp fast (entry.at_pc 0) rfl (by omega)
  let c:=resetAfterAccepted (commitMeasured (postCountSignedStep backend) rankCommitPorts)
  exact ⟨_,relocateState c.length f,execute_sequence _ _ _ _ _ _ _ commit stop count,halted_sequence _ _ _ hf,⟨next.at_pc _⟩⟩

theorem run_scored_ranks_to_decision {p:Parameters}{A base:CMatrix p.n}{j:ℕ}{initial:MachineState}{q w:ℕ}
    (sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)(backend:UniformBackend)
    (b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
    (rem k:ℕ)(rank:k+rem=paperK p.n)(s:MachineState)(r:b.Scored k s):
    let body:=continueMeasuredRank sch backend
    ∃a v f,k≤a ∧ a≤paperK p.n ∧ execute (Iterate.code body) v {s with pc:=0}=some f ∧ Halted (Iterate.code body) f ∧
         Nonempty (b.Scored a f) ∧ (a=paperK p.n ∨ f.indices 114013≤f.indices 107700):=by
  intro body
  let inv:ℕ→MachineState→Prop:=fun i a=>Nonempty (b.Scored i a)
  have advance:∀i a,i<paperK p.n → a.indices 107700<a.indices 114013 → inv i a →
      ∃u v,execute body u {a with pc:=0}=some v ∧ Halted body v ∧ v.indices 130802=i+1 ∧ v.indices 107710=paperK p.n ∧ inv (i+1) v:=by
    rintro i a lt enough ⟨r⟩
    obtain ⟨u,v,go,h,⟨next⟩⟩:=run_next_scored_rank sch hq backend b cp fast r lt enough
    exact ⟨u,v,go,h,next.measured_headers.1,next.measured_headers.2.1,⟨next⟩⟩
  obtain ⟨i,t,last,low,hi,run,h,⟨v⟩,stop⟩:=Iterate.reach_measured_stop body (paperK p.n) inv advance rem k s rank
    r.measured_headers.1 r.measured_headers.2.1 ⟨r⟩
  exact ⟨i,t,_,low,hi,run,h,⟨v.at_pc _⟩,stop⟩

end NLARootBatch.Gather
end
