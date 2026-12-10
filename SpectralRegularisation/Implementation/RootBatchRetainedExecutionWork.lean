module

public import SpectralRegularisation.Implementation.RootBatchCorrectionBasisWitnessWork
public import SpectralRegularisation.Implementation.RootBatchRetainedQualityWork

@[expose] public section

/-! Simultaneous execution and labelwise quality for the same final RAM
state, using the retained indices of the actual flag predicate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLARootGeneralCandidate NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAFFTClientStoredCandidateMatrixPrefix NLABalancedRecoveryStageSequence
  NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLASourceDiagonalisationAccuracy
open NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

open NLARootBatch NLARootLocalStagePotential NLASpectralBounds
theorem corrected_retained_execution {q R r s m lambda Q F S query X W B : ℕ} (p : Parameters)
    (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) (D : SourceData p.n r s)
    (a : MachineState) (pc : a.pc=0) (inputs : NLALocalIterationCandidateData.Inputs p.n r s lambda Q F S query X W B a)
    (stored : Stored D lambda Q F S X W a) (live : NLARootGeneralCandidate.Live p.n r s lambda Q F S query X W B)
    (oldSimple : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (hη1 : η≤1)
    (fine : ∀ j,‖vectorWords p.n a.memory query j-D.μ j‖ ≤ η*D.H⁻¹^(100*p.n))
    (score : Fin p.n→ℝ) (flags : Finset (Fin p.n)) (count : flags.card≤m)
    (observed : ∀ i,i∈flags ↔ 4*M p < score i) (accuracy : ∀ i,trueRatio D i/4≤score i) :
    ∃ (ticks : ℕ) (f : MachineState),execute (sourceCorrectionProgram sch) ticks a=some f ∧
      Halted (sourceCorrectionProgram sch) f ∧
      let Xp:=rawMatrix f.memory (f.indices 129011) p.n p.n
      let Wp:=rawMatrix f.memory (bank f 45) p.n p.n
      let z:=vectorWords p.n f.memory query
      p.n-m≤flagsᶜ.card ∧ ∀ i∈flagsᶜ,
        trueRatio D i≤16*M p ∧ ‖basisProjector Xp Wp i‖ / nearestGap z i<24*M p ∧
          ‖basisProjector Xp Wp i‖ / nearestGap z i<NLARootLocalStagePotential.Q p := by
  obtain ⟨t,f,C,run,halt,memframe,query,physical,inv,norm⟩:=
    correction_basis_witness sch hq D a pc inputs stored live oldSimple η hη hη1 fine
  refine ⟨t,f,run,halt,?_⟩
  dsimp only
  rw [physical] at inv
  rw [physical,query]
  exact retained_corrected_quality p D _ C η hη hη1 fine _ inv norm score flags count observed accuracy

end NLARootGeneralGenerator
end
