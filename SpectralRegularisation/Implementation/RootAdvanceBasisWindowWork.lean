module

public import SpectralRegularisation.Implementation.RootProtectedBasisWindowWork
public import SpectralRegularisation.Implementation.RootGeneralPhysicalReentryWork
public import SpectralRegularisation.Implementation.RootProtectedReferenceAdoptionWork

@[expose] public section

/-! The installed right columns retain the kernel-checked normalization bounds, and the installed inverse retains the general inverse bound. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10000
namespace NLARootReferenceContinuation
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootGeneralGenerator
  NLARootGeneralCandidate NLARootGeneralAuxiliaryProduct NLAFFTClientCauchyDenseCanonicalData
  NLAFFTClientStoredCandidatePrefix NLAResolventTrueVectors NLAFFTClientResolventStoredSourceData
  NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale
  NLARootReferenceSavedPointers NLAFFTClientStoredCandidateMatrixPrefix
open NLAMatrixVectorNormBridge
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

theorem advance_basis_window {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {n r s lam qr mid left query xr wr B : ℕ} (D : SourceData n r s) (a : MachineState)
    (trial proxy : ℕ) (trLo : trial≤140000) (prLo : proxy≤140000)
    (inp : NLALocalIterationCandidateData.Inputs n r s lam qr mid left query xr wr B a)
    (stored : Stored D lam qr mid left xr wr a) (live : Live n r s lam qr mid left query xr wr B)
    (old : Function.Injective D.eigenvals) (η : ℝ) (hp : 0≤η) (hu : η≤1)
    (near : ∀ j,‖vectorWords n a.memory query j-D.μ j‖≤η*D.H⁻¹^(100*n))
    (trialData : rawMatrix a.memory (a.indices trial) n n=D.B)
    (trSpan : a.indices trial+2*n*n≤B) (prSpan : a.indices proxy+2*n*n≤B) :
    ∃ (ticks : ℕ) (f : MachineState),execute (advanceProgram sch trial proxy) ticks {a with pc:=0}=some f ∧ Halted (advanceProgram sch trial proxy) f ∧
      (∀ j : Fin n,(8/9:ℝ)≤‖columnMatrix (rawMatrix f.memory (f.indices 120002) n n) j‖ ∧
        ‖columnMatrix (rawMatrix f.memory (f.indices 120002) n n) j‖≤1) ∧ ‖rawMatrix f.memory (f.indices 120003) n n‖≤2*D.H^(32*n) := by
  let code:=sourceCorrectionProgram sch
  obtain ⟨t,b,ex,hb,ct,pref,tp,ep,dim,queryOut,lo,hi,xs,ws,ending,wx,xw,diag,tiny,ret,_,rank⟩:=
    protected_correction sch ready D a trial proxy trLo prLo inp stored live old η hp hu near
  obtain ⟨alt,b',ex',hh',cols,winv⟩:=protected_scaled_basis sch hq D a trial proxy trLo prLo inp stored live old η hp hu near
  have beq:=(execute_halted_trace_unique _ _ _ _ _ _ ex ex' hb hh').2
  rw [←beq] at cols winv
  have maxB : B≤bank b 54:=by omega
  have et : b.indices (base code)+2*n*n≤bank b 54:=by rw [tp];exact trSpan.trans maxB
  obtain ⟨k,d,ed,hd,ck,buf,n0,fr,db,dx,dw,dv,de,dc⟩:=install_reference code b n dim et ending.le
  let f:=relocateState (protectProgram sch trial proxy).length d
  have total:=execute_sequence _ _ _ _ _ _ _ ex hb ed
  have halt:=halted_sequence (protectProgram sch trial proxy) (reentryProgram code) d hd
  have xval :=rawMatrix_prefix (bank b 54) (b.indices 129011) n n b d buf (by omega)
  have wval :=rawMatrix_prefix (bank b 54) (bank b 45) n n b d buf (by omega)
  refine ⟨_,f,total,halt,?_,?_⟩
  · intro j
    change (8/9:ℝ)≤‖columnMatrix (rawMatrix d.memory (d.indices 120002) n n) j‖ ∧ ‖columnMatrix (rawMatrix d.memory (d.indices 120002) n n) j‖≤1
    rw [dx,xval]
    exact cols j
  · change ‖rawMatrix d.memory (d.indices 120003) n n‖≤_
    rw [dw,wval]
    exact winv
end NLARootReferenceContinuation
end
