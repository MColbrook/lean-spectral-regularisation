module

public import SpectralRegularisation.Implementation.RootReferenceReentryMatrixWork
public import SpectralRegularisation.Implementation.RootGeneralPhysicalReentryWork

@[expose] public section

/-! A general reference change with physically materialized corrected matrix
and preserved error proxy. The low-rank source can have rectangular factors
of different ranks. All of the numerical conclusions refer to the same run. -/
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
open scoped Matrix.Norms.L2Operator

structure StoredSpans (n : ℕ) (idx : ℕ→ℕ) : Prop where
  current : idx 120001+2*n*n ≤ idx 31
  right : idx 120002+2*n*n ≤ idx 31
  inverse : idx 120003+2*n*n ≤ idx 31
  nodes : idx 120004+2*n ≤ idx 31
  proxy : idx 118000+2*n*n ≤ idx 31

attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

theorem advance_spans {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {n r s lam qr mid left query xr wr B : ℕ} (D : SourceData n r s) (a : MachineState)
    (trial proxy : ℕ) (trLo : trial≤140000) (prLo : proxy≤140000)
    (inp : NLALocalIterationCandidateData.Inputs n r s lam qr mid left query xr wr B a)
    (stored : Stored D lam qr mid left xr wr a) (live : Live n r s lam qr mid left query xr wr B)
    (old : Function.Injective D.eigenvals) (η : ℝ) (hp : 0≤η) (hu : η≤1)
    (near : ∀ j,‖vectorWords n a.memory query j-D.μ j‖≤η*D.H⁻¹^(100*n))
    (trialData : rawMatrix a.memory (a.indices trial) n n=D.B)
    (trSpan : a.indices trial+2*n*n≤B) (prSpan : a.indices proxy+2*n*n≤B) {u : ℕ} {out : MachineState}
    (eu : execute (advanceProgram sch trial proxy) u {a with pc:=0}=some out)
    (hu' : Halted (advanceProgram sch trial proxy) out) : StoredSpans n out.indices := by
  let code:=sourceCorrectionProgram sch
  obtain ⟨t,b,ex,hb,ct,pref,tp,ep,dim,queryOut,lo,hi,xs,ws,ending,wx,xw,diag,tiny,ret,_,rank⟩:=
    protected_correction sch ready D a trial proxy trLo prLo inp stored live old η hp hu near
  have maxB : B≤bank b 54:=by omega
  have et : b.indices (base code)+2*n*n≤bank b 54:=by rw [tp];exact trSpan.trans maxB
  obtain ⟨k,d,ed,hd,ck,buf,n0,fr,db,dx,dw,dv,de,dc⟩:=install_reference code b n dim et ending.le
  let f:=relocateState (protectProgram sch trial proxy).length d
  have total:=execute_sequence _ _ _ _ _ _ _ ex hb ed
  have halt:=halted_sequence (protectProgram sch trial proxy) (reentryProgram code) d hd
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ eu total hu' halt).2
  rw [same]
  change StoredSpans n d.indices
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [db,fr]
  · rw [dx,fr];omega
  · rw [dw,fr];omega
  · rw [dv,queryOut,fr];have:=live.query;omega
  · rw [de,ep,fr];omega

end NLARootReferenceContinuation
end
