module

public import SpectralRegularisation.Implementation.RootTerminalChargedReferenceWork
public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionEndpointWork
public import SpectralRegularisation.Implementation.RootIndividualFullReferenceWork

@[expose] public section

/-! A literal-input first terminal return. Both computational backends and
all word programs are fixed before the input dimension, tolerance or matrix
is supplied. The conditional guard is the selector's actual return word. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 1600
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootTerminalExecution NLARootTerminalPhase NLARootIndividualReference NLAExternalUniformMatrixBackend
  NLARootGeneralGenerator NLAFFTClientCauchyDenseTailData NLAFFTClientCauchyWholeLogClock
  NLAFFTClientBatchedCoreArbitraryLogScale NLABalancedRecoveryStageSequence NLARootTerminalDirection
open scoped Matrix.Norms.L2Operator

def firstReferenceCost (q R : ℕ) (be : UniformBackend) (C : ℝ) (n L front Ab bud : ℕ) : ℝ :=
  directionClock n L+NLARootFirstIndividualPencil.clock n+
        NLARootFirstIndividualPhase.clock be n Ab bud+101+
        (8*n^2+59+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(n+1)^2:ℕ)+
        (2*NLAVectorNormalizationProgram.clock n:ℕ)+rootCharge n L (firstPackedEnd q R n front)+
        (18*n*n:ℕ)+C*(adoptionEnvelope n 1+cofactorWeight n 1)

theorem literal_first_terminal_reference :
    ∃ (q R : ℕ) (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) (seed first full : Program) (K C : ℝ),
      0<K ∧ 0<C ∧ 2≤q ∧ first=NLARootLiteralFirstSelection.program seed ∧ full=sequenceProgram first (referenceProgram sch be) ∧
      ∀ (n : ℕ) (A0 : CMatrix n) (δ : ℝ), 2≤n → ‖A0‖≤1 → 0<δ → δ<1/2 →
      ∃ (u : ℕ) (s : MachineState) (p : Parameters) (same : p.n=n),
        p.delta=δ ∧ execute first u (initialState n A0 δ)=some s ∧ Halted first s ∧
        Result n A0 δ seed p s ∧ (u:ℝ)≤K*(n:ℝ)^3*(Real.log ((n:ℝ)/δ))^12 ∧
        (s.indices 120190=3 →
          ∃ (t : ℕ) (dir out : MachineState) (i : Fin p.n) (Ab bud : ℕ) (z : ℂ),
            execute full (u+1+t) (initialState n A0 δ)=some out ∧ Halted full out ∧
            (t:ℝ)≤firstReferenceCost q R be C n p.L (s.indices 31) Ab bud ∧
            (1≤Ab ∧ Ab≤2 ∧ bud≤2*Ab) ∧ Directions p.n s dir i ∧
            let B:=NLARootFirstIndividualPencil.B p.n dir
            let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
            Materialized p (B+E) E out ∧ potential p ⟨B,0⟩+1≤potential p ⟨physicalB p.n out,physicalE p.n out⟩) := by
  obtain ⟨q,R,sch,C,hq,_,_,hC,ready⟩:=uniform_retained_adoption
  obtain ⟨be⟩:=exists_uniform_backend_below_238
  obtain ⟨seed,first,K,eqp,hK,all⟩:=exists_verified_literal_first_selection
  refine ⟨q,R,sch,be,seed,first,sequenceProgram first (referenceProgram sch be),K,C,hK,hC,hq,eqp,rfl,?_⟩
  intro n A0 δ hn normA hp hu
  obtain ⟨u,_,s,p,ex,halt,res,_,_,cost⟩:=all n A0 δ hn hp hu normA
  have dim:=res.parameter_n
  subst n
  refine ⟨u,s,p,rfl,res.parameter_delta,ex,halt,res,cost,?_⟩
  intro flag
  obtain ⟨t,dir,last,i,Ab,bud,z,et,ht,ct,budget,d,M,gain⟩:=terminal_reference_charged sch hq ready be p res flag normA
  let out:=relocateState first.length last
  let B:=NLARootFirstIndividualPencil.B p.n dir
  let E:=((p.radius:ℂ)*z) • NLARootFirstIndividualPencil.F p.n dir
  have ret : Materialized p (B+E) E out:=by
    obtain ⟨dd,fr,px,wx,xw,mat,inj,si,rnk,size,keep⟩:=M
    exact ⟨dd,fr,px,wx,xw,mat,inj,si,rnk,size,keep⟩
  exact ⟨t,dir,out,i,Ab,bud,z,execute_sequence _ _ _ _ _ _ _ ex halt et,halted_sequence _ _ _ ht,
    ct,budget,d,ret,gain⟩
end NLARootTerminalContinuation
end
