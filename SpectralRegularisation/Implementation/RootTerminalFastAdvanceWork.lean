module

public import SpectralRegularisation.Implementation.RootTerminalAdvanceChargeTraceWork
public import SpectralRegularisation.Implementation.RootTerminalFastTrialWork
public import SpectralRegularisation.Implementation.RootTerminalSharpPhaseClockWork
public import SpectralRegularisation.Implementation.RootTerminalQuadraticDirectionsEndWork
public import SpectralRegularisation.Implementation.RootTerminalLoopAdvanceWork
public import SpectralRegularisation.Implementation.RootTerminalLoopDirectionEndWork
public import SpectralRegularisation.Implementation.RootTerminalLoopTrialTariffWork
public import SpectralRegularisation.Implementation.RootTerminalLoopAdoptionTariffWork
public import SpectralRegularisation.Implementation.RootTerminalLoopMachineAmplitudeWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 2000
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
  NLARootIndividualReference NLARootLiteralFirstSelection NLARootTerminalExecution NLARootTerminalPhase
open scoped Matrix.Norms.L2Operator

def fastLoopAdvance {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (fastLoopUpdate sch be) (updatedAdoptionSuffix sch)

def fastAdvanceFixed (q R : ℕ) (C : ℝ) (p : Parameters) : ℝ :=
  (((NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+121000)*(p.n+1)^2*p.L^2
    +80*(p.n+1)^2+17+NLARootFirstIndividualPencil.clock p.n
    +29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2+2*NLAVectorNormalizationProgram.clock p.n+96+50:ℕ):ℝ)
    +29+(18*p.n*p.n:ℕ)+C*(adoptionEnvelope p.n 1+cofactorWeight p.n 1)

theorem fast_advance_charge_trace {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (terminal : ¬accelerated p)
    (j : ℕ) (s : MachineState) (cp : LoopCheckpoint p base j s) (bad : s.indices 114013≠0) :
    ∃ (v amp bud : ℕ) (g : MachineState) (trial proxy : CMatrix p.n),
      execute (fastLoopAdvance sch be) v {s with pc:=0}=some g ∧ Halted (fastLoopAdvance sch be) g ∧
      Materialized p trial proxy g ∧ StoredSpans p.n g.indices ∧ InstalledNorms p g ∧
      TerminalLedger p base (j+1) ⟨physicalB p.n g,physicalE p.n g⟩ ∧
      (amp:ℝ)≤2+128*(p.n:ℝ)*Real.sqrt ((paperM p.n p.depth:ℝ)*(p.L:ℝ)) ∧ bud≤2*amp ∧
      (v:ℝ)≤fastAdvanceFixed q R C p+NLARootFirstIndividualPhase.clock be p.n amp bud+
        rootCharge p.n p.L (advanceFront q R p.n (s.indices 31)) := by
  obtain ⟨b,r,B0,E0,m,h,fit,scan,ctrl⟩:=cp.witness
  let basis:=loop_basis seed h m scan.spans scan.frame
  obtain ⟨t,dir,i,en,hn,clock,violate,d,dd⟩:=quadratic_directions_end fit scan scan.frame terminal bad scan.energies
  obtain ⟨a,l,t',u,amp,bud,w,phased,updated,ew,hw,eu,hu,ca,cl,ct,cm,scalar,limits,phase,avoid,gain,keep,nd,lo,l1,l2,mem,mb,me,carry,raw,front⟩:=
    fast_trial_tariff sch hq be ctrl scan basis (E:=physicalE p.n b) rfl en hn d terminal violate
  obtain ⟨kc,rt,rc,packed,last,ek,el,hl,ck,rr,cc,mat,sp,well,ret⟩:=
    loop_adoption_tariff sch hq adopt seed h m scan.spans fit scan.frame d phase gain avoid carry raw (by omega) l2 mb me keep
  have size:=terminal_sharp_amplitude seed h (NLARootFirstIndividualPencil.F p.n dir) (direction_frobenius_one p basis d violate) limits.2.1
  have stepLedger:=loop_accept_corrected seed h m scan.spans scan.frame d phase mat ret
  have complete:=execute_sequence _ _ _ _ _ _ _ eu hu el
  have halt:=halted_sequence (fastLoopUpdate sch be) (updatedAdoptionSuffix sch) last hl
  refine ⟨_,amp,bud,_,_,_,complete,halt,materialized_pc mat _,sp,individual_materialized_norms_pc well _,stepLedger,size,limits.2.2,?_⟩
  rw [front,dd] at rr
  change (rt:ℝ)≤rootCharge p.n p.L (advanceFront q R p.n (s.indices 31)) at rr
  have fixedCost : a+l+u+kc+25≤(NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+121000)*(p.n+1)^2*p.L^2
      +80*(p.n+1)^2+17+NLARootFirstIndividualPencil.clock p.n
      +29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2+2*NLAVectorNormalizationProgram.clock p.n+96+50:=by omega
  unfold fastAdvanceFixed
  have realCost := (Nat.cast_le (α:=ℝ)).mpr fixedCost
  push_cast at realCost cc ⊢
  linarith only [realCost,ct,rr,cc]
#print axioms fast_advance_charge_trace
end NLARootTerminalContinuation
end
