module

public import SpectralRegularisation.Implementation.RootReferenceSavedPointersWork
public import SpectralRegularisation.Implementation.RootGeneralRetainedAdoptionWork
public import SpectralRegularisation.Implementation.RootIndividualCandidateDataWork
public import SpectralRegularisation.Implementation.BalancedRecoveryStageSequenceWork

@[expose] public section

/-! Preserve the trial matrix and nominal error proxy across a general
low-rank reference change. The three extra index writes and the jump
are charged. The old arrays, new factors, and eigensystem all refer
to buffers of the same halted machine. -/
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
open scoped Matrix.Norms.L2Operator

def protectProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (trial proxy : ℕ) :=
  let p:=sourceCorrectionProgram sch
  sequenceProgram (program (saves p trial proxy)) p

attribute [local irreducible] sourceCorrectionProgram NLARootReferenceSavedPointers.base

theorem protected_correction {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) {C : ℝ}
    (ready : FastRetainedAdoption sch C) {n r s lambda Q F S query X W B : ℕ} (D : SourceData n r s)
    (state : MachineState) (trial proxy : ℕ) (lo : trial≤140000) (lo' : proxy≤140000)
    (inp : NLALocalIterationCandidateData.Inputs n r s lambda Q F S query X W B state)
    (stored : Stored D lambda Q F S X W state) (live : Live n r s lambda Q F S query X W B)
    (old : Function.Injective D.eigenvals) (η : ℝ) (hη : 0≤η) (η1 : η≤1)
    (fine : ∀ j,‖vectorWords n state.memory query j-D.μ j‖≤η*D.H⁻¹^(100*n)) :
    let code:=sourceCorrectionProgram sch
    ∃ (ticks : ℕ) (out : MachineState),
      execute (protectProgram sch trial proxy) ticks {state with pc:=0}=some out ∧ Halted (protectProgram sch trial proxy) out ∧
      (ticks:ℝ)≤4+C*(adoptionEnvelope n (max r s)+cofactorWeight n (max r s)) ∧ Prefix B state out ∧
      out.indices (base code)=state.indices trial ∧ out.indices (base code+1)=state.indices proxy ∧
      out.indices 129000=n ∧ out.indices 129007=query ∧ B≤bank out 46 ∧ bank out 46≤bank out 53 ∧
      out.indices 129011+2*n*n≤bank out 46 ∧ bank out 45+2*n*n≤bank out 46 ∧ bank out 53+2*n*n=bank out 54 ∧
      let z:=vectorWords n state.memory query
      let Xp:=rawMatrix out.memory (out.indices 129011) n n
      let Wp:=rawMatrix out.memory (bank out 45) n n
      let Δ:=rawMatrix out.memory (bank out 53) n n
      Wp*Xp=1 ∧ Xp*Wp=1 ∧ D.B+Δ=Xp*diagonal z*Wp ∧ Real.sqrt (frobeniusSquared Δ)≤η ∧
      (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖(D.B+Δ).charpoly.discr‖ ∧
      Δ=rawMatrix out.memory (bank out 47) n r*rawMatrix out.memory (bank out 52) r n ∧ Δ.rank≤r := by
  intro code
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
  obtain ⟨u,f,ef,hf,ct,pref,dim,_,_,queryOut,front,span,bx,bw,ending,wx,xw,_,_,tiny,diag,_,ret,fac,rank⟩:=
    ready D a rfl inp' st live old η hη η1 near
  have keep:=recover code u trial proxy state f lo lo' ef
  have trace:=execute_sequence (program (saves code trial proxy)) code {state with pc:=0}
    (saved code trial proxy state) f 3 u ex hh ef
  have endp:=halted_sequence (program (saves code trial proxy)) code f hf
  rw [m] at diag
  refine ⟨_,_,trace,endp,?_,?_,?_⟩
  · push_cast;linarith only [ct]
  · intro i hi
    exact (pref i hi).trans (congrFun m i)
  · dsimp only [relocateState,bank] at keep dim queryOut front span bx bw ending wx xw diag tiny ret fac rank ⊢
    exact ⟨keep.1,keep.2,dim,queryOut,front,span,bx,bw,ending,wx,xw,diag,tiny,ret,fac,rank⟩

end NLARootReferenceContinuation
end
