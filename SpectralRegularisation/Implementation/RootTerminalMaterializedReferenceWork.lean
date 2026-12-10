module

public import SpectralRegularisation.Implementation.RootTerminalPackedExecutionWork
public import SpectralRegularisation.Implementation.RootIndividualMaterializedMatchWork
public import SpectralRegularisation.Implementation.RootChargedChainEndpointWork

@[expose] public section

/-! The first terminal choice is followed by the executable root matching
and protected reference change. The updated matrix, error proxy, basis,
inverse and eigenvalues belong to the same halted state. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 1600
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLARootIndividualCoordinateCall NLARootIndividualReference NLAResolventTrueVectors
  NLARootReferenceContinuation NLAFFTClientCauchyDenseCanonicalData NLAUniformMatrixScheduler
  NLAExternalUniformMatrixBackend NLABalancedRecoveryStageSequence NLARootGeneralCandidate
  NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock NLAFFTClientBatchedCoreArbitraryLogScale
open NLARootTerminalPhase NLARootTerminalDirection NLARootGeneralGenerator NLARootGeneralAuxiliaryLayout NLARootGeneralAuxiliaryProduct NLARootGeneralInverse NLAFFTClientResolventStoredSourceData NLAFFTClientStoredCandidatePrefix NLARootOldPoleOneColumn
open scoped Matrix.Norms.L2Operator

def referenceStages {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) : List Program :=
  [packedProgram sch be,NLARootAdoptionRoot.rootProgram,NLANaturalIndexCode.program candidateSet,advanceProgram sch 127205 111013]
def referenceSize {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  ((referenceStages sch be).map List.length).sum
def referenceProgram {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  chainCode (referenceStages sch be) 0 (referenceSize sch be)++[.halt]
theorem reference_end {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) (s : MachineState)
    (pc : s.pc=referenceSize sch be) : Halted (referenceProgram sch be) s:=by
  have h:=instruction_at_prefix (chainCode (referenceStages sch be) 0 (referenceSize sch be)) [] .halt
  rw [chainCode_length] at h
  simpa only [Halted,referenceProgram,referenceSize,pc] using h

attribute [local irreducible] packedProgram referenceSize advanceProgram NLARootAdoptionRoot.rootProgram
private theorem materialized_at_pc {p : Parameters} {T E : CMatrix p.n} {s : MachineState}
    (m : Materialized p T E s) (k : ℕ) : Materialized p T E {s with pc:=k} :=
  ⟨m.dimension,m.frontier,m.error,m.left_inverse,m.right_inverse,m.diagonalization,m.injective,
    m.simple,m.rank,m.small,m.retention⟩

private theorem gain_at_pc {p : Parameters} {s : MachineState} {v : ℝ} (k : ℕ)
    (g : v≤potential p ⟨physicalB p.n s,physicalE p.n s⟩) :
    v≤potential p ⟨physicalB p.n {s with pc:=k},physicalE p.n {s with pc:=k}⟩:=g

theorem terminal_reference {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q) {C : ℝ}
    (ready : FastRetainedAdoption sch C) (be : UniformBackend) (p : Parameters) {A0 : CMatrix p.n} {δ : ℝ}
    {seed : Program} {s : MachineState} (h : Result p.n A0 δ seed p s) (flag : s.indices 120190=3) (normA : ‖A0‖≤1) :
    ∃ (total : ℕ) (dir input out : MachineState) (i : Fin p.n) (Ab bud : ℕ) (z : ℂ),
      execute (referenceProgram sch be) total {s with pc:=0}=some out ∧ Halted (referenceProgram sch be) out ∧
      (total:ℝ)≤directionClock p.n p.L+NLARootFirstIndividualPencil.clock p.n+
        NLARootFirstIndividualPhase.clock be p.n Ab bud+101+
        (8*p.n^2+59+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2:ℕ)+
        (2*NLAVectorNormalizationProgram.clock p.n:ℕ)+NLARootAdoptionRoot.timeBudget {input with pc:=0}+
        (18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1) ∧
      (1≤Ab ∧ Ab≤2 ∧ bud≤2*Ab) ∧ Directions p.n s dir i ∧
      let B:=NLARootFirstIndividualPencil.B p.n dir
      let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
      Materialized p (B+E) E out ∧ potential p ⟨B,0⟩+1≤potential p ⟨physicalB p.n out,physicalE p.n out⟩ := by
  obtain ⟨a,dir,input,i,Ab,bud,z,D,ea,ha,ca,budget,d,dim,level,geo,matchB,loc,den,inj,st,sp,trial,bval,err,gain⟩:=
    packed_terminal sch hq be p h flag normA
  have tr : input.indices 127205+2*p.n*p.n≤ input.indices 31:=by simpa only [Nat.mul_assoc] using st
  have pr : input.indices 111013+2*p.n*p.n≤ input.indices 31:=by simpa only [Nat.mul_assoc] using sp
  have tb : rawMatrix input.memory (input.indices 127205) p.n p.n=D.B:=by rw [NLARootInitialCandidateFrames.raw_square];exact trial.symm
  obtain ⟨k,l,mid,last,ek,hk,el,hl,ck,cl,M⟩:=materialized_matched sch ready input p D geo dim level den matchB loc inj tr pr tb
  have pe : rawMatrix input.memory (input.indices 111013) p.n p.n=
      ((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir:=by rw [NLARootInitialCandidateFrames.raw_square];exact err
  have M0:=M
  rw [pe,bval] at M
  obtain ⟨ec,hc,_⟩:=candidate_exec mid
  let total:=a+1+(k+1+(10+1+(l+1+0)))
  have trace : ChainExecution (referenceStages sch be) {s with pc:=0} total last:=
    .cons _ _ _ input last a _ ea ha (.cons _ _ input mid last k _ ek hk
      (.cons _ _ mid (candidateReady mid) last 10 _ ec hc (.cons _ [] (candidateReady mid) last last l 0 el hl (.nil last))))
  have ex:=NLARootChargedChainEndpoint.chain_executes (referenceStages sch be) (referenceSize sch be)
    (by simp [referenceStages]) {s with pc:=0} last total rfl (by exact trace)
  let final:={last with pc:=referenceSize sch be}
  have finalGain : potential p ⟨NLARootFirstIndividualPencil.B p.n dir,0⟩+1≤potential p ⟨physicalB p.n last,physicalE p.n last⟩ := by
    have cancel : D.B+(physicalB p.n last-D.B)=physicalB p.n last:=by abel
    have ret : (9/10:ℝ)*‖D.B.charpoly.discr‖≤‖(D.B+(physicalB p.n last-D.B)).charpoly.discr‖:=by
      rw [cancel];exact M0.retention
    have g:=gain (physicalB p.n last-D.B) M0.small ret
    change _≤potential p ⟨D.B+(physicalB p.n last-D.B),_⟩ at g
    rw [M.error,←err]
    simpa only [cancel] using g
  refine ⟨total,dir,input,final,i,Ab,bud,z,ex,reference_end sch be final rfl,?_,budget,d,materialized_at_pc M _,gain_at_pc (referenceSize sch be) finalGain⟩
  · dsimp only [total]
    push_cast at ca ck cl ⊢
    linarith only [ca,ck,cl]
end NLARootTerminalContinuation
end
