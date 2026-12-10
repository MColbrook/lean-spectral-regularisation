module

public import SpectralRegularisation.Implementation.RootTerminalLoopUpdateWork
public import SpectralRegularisation.Implementation.RootTerminalLoopAdoptionWork
public import SpectralRegularisation.Implementation.RootTerminalLoopCheckpointWork
public import SpectralRegularisation.Implementation.RootTerminalLoopAcceptedLedgerWork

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

def loopAdvance {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (loopUpdate sch be) (updatedAdoptionSuffix sch)

theorem loop_checkpoint_advance {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} (seed : TerminalSeed p A base) (small : p.n<1048576)
    (k : ℕ) (s : MachineState) (cp : LoopCheckpoint p base k s) (bad : s.indices 114013≠0) :
    ∃ (t : ℕ) (g : MachineState) (trial proxy : CMatrix p.n),
      execute (loopAdvance sch be) t {s with pc:=0}=some g ∧ Halted (loopAdvance sch be) g ∧
      Materialized p trial proxy g ∧ StoredSpans p.n g.indices ∧ InstalledNorms p g ∧
      TerminalLedger p base (k+1) ⟨physicalB p.n g,physicalE p.n g⟩ := by
  obtain ⟨b,r,B0,E0,m,h,fit,scan,ctrl⟩:=cp.witness
  let basis:=loop_basis seed h m scan.spans scan.frame
  obtain ⟨t,dir,i,en,hn,clock,violate,d⟩:=loop_fixed_recurrent_directions fit scan scan.frame small bad scan.energies
  obtain ⟨a,l,t',u,amp,bud,w,phased,updated,ew,hw,eu,hu,ca,cl,ct,cm,scalar,limits,phase,avoid,gain,keep,nd,lo,l1,l2,mem,mb,me,carry,raw⟩:=
    loop_trial_norm_ports sch hq be ctrl scan basis (E:=physicalE p.n b) rfl en hn d small violate
  obtain ⟨kc,rt,rc,packed,last,ek,el,hl,ck,rr,cc,mat,sp,well,ret⟩:=
    loop_trial_adoption sch hq adopt seed h m scan.spans fit scan.frame d phase gain avoid carry raw (by omega) l2 mb me keep
  have stepLedger:=loop_accept_corrected seed h m scan.spans scan.frame d phase mat ret
  have complete:=execute_sequence _ _ _ _ _ _ _ eu hu el
  have halt:=halted_sequence (loopUpdate sch be) (updatedAdoptionSuffix sch) last hl
  exact ⟨_,_,_,_,complete,halt,materialized_pc mat _,sp,individual_materialized_norms_pc well _,stepLedger⟩
#print axioms loop_checkpoint_advance
end NLARootTerminalContinuation
end

