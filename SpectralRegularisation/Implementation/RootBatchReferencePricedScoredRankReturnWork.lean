module

public import SpectralRegularisation.Implementation.RootBatchReferenceScoredExitScalarClockWork
public import SpectralRegularisation.Implementation.RootAssemblyActualTrialSharpPriceWork
public import SpectralRegularisation.Implementation.RootBatchScoredRankExitWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace NLARootBatch.Log.Correction
open NLARootGeneralGenerator NLARootPhaseParameters NLARootBatch.ExactHead NLARootBatch.ReferenceTransport
 NLAFFTClientBatchedCoreArbitraryLogScale NLARootLocalStagePotential NLARootTerminalClock
 NLAUniformThinProductRuntime NLARootBatch.ActualTrial


open NLABalancedRecoveryStageSequence DeterministicSpectralRegularisation NLARootIndividualReference NLARootBatch.ReferenceStarter
 NLARootBatch.Log.Pack NLARootBatch.MixedReference NLARootBatch.PricedIteration NLARootBatch.Log

/-- The measured strict-count stop and the rank-horizon stop execute the same physical
return here. The fixed guard or dispatch overhead may be billed with this return. -/
theorem priced_return_from_scored_rank {q w:ℕ}(sch:NLAFixedRankMatrix.Scheme q w)(hq:2≤q)(hw:q*q≤w)
    (gap:(w:ℝ)<(q:ℝ)^(119/50:ℝ)){C:ℝ}(adopt:FastRetainedAdoption sch C)(extra:ℕ):
    ∃ Z:ℝ,0<Z ∧ ∀ {p:Parameters}{A base:CMatrix p.n}{j k:ℕ}{initial a:MachineState}
      (b:ObservedBatch p A base j initial)(cp:IndividualCheckpoint p A base j initial)(fast:accelerated p)
      (r:b.Scored k a)(qcap:k≤paperK p.n), (k=paperK p.n ∨ a.indices 114013≤a.indices 107700) →
      ∃ (ticks:ℕ)(f:MachineState),
        execute (sequenceProgram (physicalExitMatrices sch) (chooseExit sch)) ticks {a with pc:=0}=some f ∧
        Halted (sequenceProgram (physicalExitMatrices sch) (chooseExit sch)) f ∧ exitOutcome p A base j k initial f ∧
        ((ticks+extra:ℕ):ℝ)≤Z*(paperK p.n:ℝ)*(p.n:ℝ)^(1+545/576:ℝ)*(p.L:ℝ)^11 ∧
        ((ticks+extra:ℕ):ℝ)≤Z*(p.n:ℝ)^3*(p.L:ℝ)^12 :=by
  obtain ⟨Z,pos,cost⟩:=scored_exit_scalar_clock q w hq hw gap C extra
  refine ⟨Z,pos,?_⟩
  intro p A base j k initial a b cp fast r qcap branch
  obtain ⟨t,v,u,f,run,halt,out,tPrice,vPrice,uPrice⟩:=
    return_from_scored_rank sch hq adopt b cp fast r b.observation.injective qcap branch
  obtain ⟨_,_,_,_,kn,_⟩:=r.entry.ledger.query_window cp fast qcap rfl b.startClose b.startDiscriminant
  have bound:=cost p k r.r r.l t v u qcap (r.nl.2.trans kn) r.nr.2 r.nl.2 tPrice vPrice uPrice
  refine ⟨_,f,run,halt,out,?_,?_⟩
  · simpa only [paperK,exitClockScale,exitPhaseSize,mul_assoc] using bound
  · have full:= bound.trans (mul_le_mul_of_nonneg_left (exit_scales_le_cubic p) pos.le)
    simpa only [mul_assoc] using full
end NLARootBatch.Log.Correction
end
