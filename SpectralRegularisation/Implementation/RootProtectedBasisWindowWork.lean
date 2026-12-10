module

public import SpectralRegularisation.Implementation.RootCorrectedBasisWindowWork
public import SpectralRegularisation.Implementation.RootProtectedReferenceAdoptionWork
public import SpectralRegularisation.Implementation.RootGeneralRetainedAdoptionWork
public import SpectralRegularisation.Implementation.RootIndividualCandidateDataWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Transport the actual normalized basis throughout pointer protection and physical installation. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 8000
namespace NLARootReferenceContinuation
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
  NLARootGeneralGenerator NLARootGeneralCandidate NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct
  NLARootGeneralInverse NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidatePrefix
  NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData NLAFFTClientCauchyDenseTailData
  NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale NLARootReferenceSavedPointers
open NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

theorem protected_scaled_basis {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {n r s lambda Q F S query X W B : ℕ} (D : SourceData n r s)
    (state : MachineState) (trial proxy : ℕ) (lo : trial≤140000) (lo' : proxy≤140000)
    (inp : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B state)
    (stored : Stored D lambda Q F S X W state) (live : Live n r s lambda Q F S query X W B)
    (old : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (η1 : η≤1)
    (fine : ∀ j,‖vectorWords n state.memory query j-D.μ j‖≤η*D.H⁻¹^(100*n)) :
    ∃ (ticks : ℕ) (f : MachineState), execute (protectProgram sch trial proxy) ticks {state with pc:=0}=some f ∧ Halted (protectProgram sch trial proxy) f ∧
      (∀ j : Fin n,(8/9:ℝ)≤‖columnMatrix (rawMatrix f.memory (f.indices 129011) n n) j‖ ∧
        ‖columnMatrix (rawMatrix f.memory (f.indices 129011) n n) j‖≤1) ∧ ‖rawMatrix f.memory (bank f 45) n n‖≤2*D.H^(32*n) := by
  let code:=sourceCorrectionProgram sch
  let a:={(saved code trial proxy state) with pc:=0}
  obtain ⟨ex,hh,memory,_,low,_,_⟩:=save_correct code trial proxy state lo lo'
  have m : a.memory=state.memory:=memory
  have inp' : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B a :=
    ⟨(low 0 (by decide)).trans inp.n_eq,(low 1 (by decide)).trans inp.r_eq,(low 2 (by decide)).trans inp.s_eq,
     (low 15 (by decide)).trans inp.lambda_eq,(low 16 (by decide)).trans inp.Q_eq,(low 17 (by decide)).trans inp.F_eq,
     (low 18 (by decide)).trans inp.S_eq,(low 19 (by decide)).trans inp.z_eq,(low 20 (by decide)).trans inp.X_eq,
     (low 21 (by decide)).trans inp.W_eq,(low 31 (by decide)).trans inp.B_eq⟩
  have st : Stored D lambda Q F S X W a:=NLARootGeneralCandidate.source_state_memory stored m
  have near (j : Fin n) : ‖vectorWords n a.memory query j-D.μ j‖≤η*D.H⁻¹^(100*n):=by rw [m];exact fine j
  obtain ⟨u,f,ef,hf,cols,winv⟩:=correction_scaled_basis sch hq D a rfl inp' st live old η hη η1 near
  have trace:=execute_sequence (program (saves code trial proxy)) code {state with pc:=0}
    (saved code trial proxy state) f 3 u ex hh ef
  exact ⟨_,_,trace,halted_sequence _ _ _ hf,cols,winv⟩
end NLARootReferenceContinuation
end
