module

public import SpectralRegularisation.Implementation.RootTerminalAdvanceChargeTraceWork
public import SpectralRegularisation.Implementation.RootGeneralTerminalTrialWork
public import SpectralRegularisation.Implementation.RootGeneralTerminalDirectionEndWork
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

theorem loop_advance_charge_trace_terminal {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (terminal : ¬accelerated p)
    (j : ℕ) (s : MachineState) (cp : LoopCheckpoint p base j s) (bad : s.indices 114013≠0) :
    ∃ (v amp bud : ℕ) (g : MachineState) (trial proxy : CMatrix p.n),
      execute (loopAdvance sch be) v {s with pc:=0}=some g ∧ Halted (loopAdvance sch be) g ∧
      Materialized p trial proxy g ∧ StoredSpans p.n g.indices ∧ InstalledNorms p g ∧
      TerminalLedger p base (j+1) ⟨physicalB p.n g,physicalE p.n g⟩ ∧
      (amp:ℝ)≤2+2^28*(p.n:ℝ)^4*(p.L:ℝ) ∧ bud≤2*amp ∧
      (v:ℝ)≤advanceFixed q R C p+NLARootFirstIndividualPhase.clock be p.n amp bud+
        rootCharge p.n p.L (advanceFront q R p.n (s.indices 31)) := by
  obtain ⟨b,r,B0,E0,m,h,fit,scan,ctrl⟩:=cp.witness
  let basis:=loop_basis seed h m scan.spans scan.frame
  obtain ⟨t,dir,i,en,hn,clock,violate,d,dd⟩:=loop_directions_end_terminal fit scan scan.frame terminal bad scan.energies
  obtain ⟨a,l,t',u,amp,bud,w,phased,updated,ew,hw,eu,hu,ca,cl,ct,cm,scalar,limits,phase,avoid,gain,keep,nd,lo,l1,l2,mem,mb,me,carry,raw,front⟩:=
    loop_trial_tariff_terminal sch hq be ctrl scan basis (E:=physicalE p.n b) rfl en hn d terminal violate
  obtain ⟨kc,rt,rc,packed,last,ek,el,hl,ck,rr,cc,mat,sp,well,ret⟩:=
    loop_adoption_tariff sch hq adopt seed h m scan.spans fit scan.frame d phase gain avoid carry raw (by omega) l2 mb me keep
  have size:=loop_machine_amplitude seed h m scan.spans scan.frame d phase limits.2.1
  have stepLedger:=loop_accept_corrected seed h m scan.spans scan.frame d phase mat ret
  have complete:=execute_sequence _ _ _ _ _ _ _ eu hu el
  have halt:=halted_sequence (loopUpdate sch be) (updatedAdoptionSuffix sch) last hl
  refine ⟨_,amp,bud,_,_,_,complete,halt,materialized_pc mat _,sp,individual_materialized_norms_pc well _,stepLedger,size,limits.2.2,?_⟩
  rw [front,dd] at rr
  change (rt:ℝ)≤rootCharge p.n p.L (advanceFront q R p.n (s.indices 31)) at rr
  have fixedCost : a+l+u+kc+25≤NLAIndividualAllocatedDirectionsProgram.headerAssignments.length+500*(p.n+1)^2+178*p.n+16*recurringBits p+255
      +80*(p.n+1)^2+17+NLARootFirstIndividualPencil.clock p.n
      +29+2*NLAIndividualComplexRankOneUpdateCode.coefficient q R*(p.n+1)^2+2*NLAVectorNormalizationProgram.clock p.n+96+50:=by omega
  unfold advanceFixed
  have realCost := (Nat.cast_le (α:=ℝ)).mpr fixedCost
  push_cast at realCost cc ⊢
  linarith only [realCost,ct,rr,cc]
#print axioms loop_advance_charge_trace_terminal
end NLARootTerminalContinuation
end
