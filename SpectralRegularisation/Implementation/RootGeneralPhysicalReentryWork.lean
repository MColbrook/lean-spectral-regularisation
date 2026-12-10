module

public import SpectralRegularisation.Implementation.RootReferenceReentryMatrixWork
public import SpectralRegularisation.Implementation.RootProtectedReferenceAdoptionWork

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

def advanceProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (trial proxy : ℕ) :=
  sequenceProgram (protectProgram sch trial proxy) (reentryProgram (sourceCorrectionProgram sch))

attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

theorem advance {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) {C : ℝ} (ready : FastRetainedAdoption sch C)
    {n r s lam qr mid left query xr wr B : ℕ} (D : SourceData n r s) (a : MachineState)
    (trial proxy : ℕ) (trLo : trial≤140000) (prLo : proxy≤140000)
    (inp : NLALocalIterationCandidateData.Inputs n r s lam qr mid left query xr wr B a)
    (stored : Stored D lam qr mid left xr wr a) (live : Live n r s lam qr mid left query xr wr B)
    (old : Function.Injective D.eigenvals) (η : ℝ) (hp : 0≤η) (hu : η≤1)
    (near : ∀ j,‖vectorWords n a.memory query j-D.μ j‖≤η*D.H⁻¹^(100*n))
    (trialData : rawMatrix a.memory (a.indices trial) n n=D.B)
    (trSpan : a.indices trial+2*n*n≤B) (prSpan : a.indices proxy+2*n*n≤B) :
    ∃ (ticks : ℕ) (f : MachineState),
      execute (advanceProgram sch trial proxy) ticks {a with pc:=0}=some f ∧ Halted (advanceProgram sch trial proxy) f ∧
      (ticks:ℝ)≤29+(18*n*n:ℕ)+C*(adoptionEnvelope n (max r s)+cofactorWeight n (max r s)) ∧ Prefix B a f ∧
      let X:=rawMatrix f.memory (f.indices 120002) n n
      let W:=rawMatrix f.memory (f.indices 120003) n n
      let current:=rawMatrix f.memory (f.indices 120001) n n
      let E:=rawMatrix f.memory (f.indices 118000) n n
      let val:=vectorWords n f.memory (f.indices 120004)
      f.indices 0=n ∧ f.indices 120001+2*n*n=f.indices 31 ∧ f.indices 120004=query ∧
      E=rawMatrix a.memory (a.indices proxy) n n ∧ W*X=1 ∧ X*W=1 ∧ current=X*diagonal val*W ∧
      (current-D.B).rank≤r ∧ Real.sqrt (frobeniusSquared (current-D.B))≤η ∧
      (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖current.charpoly.discr‖ := by
  let code:=sourceCorrectionProgram sch
  obtain ⟨t,b,ex,hb,ct,pref,tp,ep,dim,queryOut,lo,hi,xs,ws,ending,wx,xw,diag,tiny,ret,_,rank⟩:=
    protected_correction sch ready D a trial proxy trLo prLo inp stored live old η hp hu near
  have maxB : B≤bank b 54:=by omega
  have et : b.indices (base code)+2*n*n≤bank b 54:=by rw [tp];exact trSpan.trans maxB
  obtain ⟨k,d,ed,hd,ck,buf,n0,fr,db,dx,dw,dv,de,dc⟩:=install_reference code b n dim et ending.le
  let f:=relocateState (protectProgram sch trial proxy).length d
  have total:=execute_sequence _ _ _ _ _ _ _ ex hb ed
  have halt:=halted_sequence (protectProgram sch trial proxy) (reentryProgram code) d hd
  have entire : Prefix B a d:=fun i h=>(buf i (lt_of_lt_of_le h maxB)).trans (pref i h)
  have oldB : rawMatrix b.memory (b.indices (base code)) n n=D.B:=by
    rw [tp];exact (rawMatrix_prefix B _ n n a b pref trSpan).trans trialData
  rw [oldB] at dc
  have epr : rawMatrix d.memory (d.indices 118000) n n=rawMatrix a.memory (a.indices proxy) n n:=by
    rw [de,ep];exact rawMatrix_prefix B _ n n a d entire prSpan
  have xval :=rawMatrix_prefix (bank b 54) (b.indices 129011) n n b d buf (by omega)
  have wval :=rawMatrix_prefix (bank b 54) (bank b 45) n n b d buf (by omega)
  have qs : query+2*n≤B:=live.query
  have vval : vectorWords n d.memory query=vectorWords n a.memory query:=nodeVector_prefix B query n a d entire qs
  have diff : rawMatrix d.memory (d.indices 120001) n n-D.B=rawMatrix b.memory (bank b 53) n n:=by rw [dc];abel
  refine ⟨_,f,total,halt,?_,entire,?_⟩
  · have ck':=(Nat.cast_le (α:=ℝ)).2 ck
    push_cast at ck' ⊢
    linarith only [ct,ck']
  · dsimp only [f,relocateState]
    refine ⟨n0,by rw [db,fr],dv.trans queryOut,epr,?_,?_,?_,?_,?_,?_⟩
    · rw [dx,dw,xval,wval];exact wx
    · rw [dx,dw,xval,wval];exact xw
    · rw [dc,dx,dw,dv,queryOut,xval,wval,vval];exact diag
    · rw [diff];exact rank
    · rw [diff];exact tiny
    · rw [dc];exact ret

end NLARootReferenceContinuation
end
