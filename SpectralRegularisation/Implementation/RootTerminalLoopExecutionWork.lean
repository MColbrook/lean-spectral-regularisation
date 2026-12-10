module

public import SpectralRegularisation.Implementation.RootTerminalLoopReferenceFrameWork
public import SpectralRegularisation.Implementation.RootTerminalLoopCheckpointWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSettingsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopFiniteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootIndividualReference
  NLARootTerminalExecution NLARootRecurrentSelector NLARootInstalledArrayViews NLARootReferenceContinuation
  NLABalancedRecoveryStageSequence NLARootLiteralFirstSelection
open scoped Matrix.Norms.L2Operator

def loopBody (code : Program) := sequenceProgram (NLARootPenaltyParameters.guarded code) loopScanProgram

theorem advance_and_scan {p : Parameters} {base B E : CMatrix p.n} {j t : ℕ} {s f : MachineState}
    {code : Program} (ex : execute code t {s with pc:=0}=some f) (halt : Halted code f)
    (params : LoopControls p s) (mat : Materialized p B E f) (spans : StoredSpans p.n f.indices)
    (fit : InstalledNorms p f) (ledger : TerminalLedger p base (j+1) ⟨physicalB p.n f,physicalE p.n f⟩) :
    ∃ (u : ℕ) (g r : MachineState),execute (loopBody code) (t+11+1+u) {s with pc:=0}=some g ∧ Halted (loopBody code) g ∧
      u≤25+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth r+1)) ∧ LoopCheckpoint p base (j+1) g := by
  obtain ⟨a,ea,ha,mem,hd,hr,hl,_,ix⟩:=NLARootPenaltyParameters.guarded_run code s f t ex halt
  have ap : LoopControls p a:=⟨hd.trans params.delta,hr.trans params.radius,hl.trans params.level⟩
  obtain ⟨ma,sp,well,h⟩:=equal_reference_transport mat spans fit ledger (penalty_reference_equal mem ix)
  obtain ⟨u,r,g,eg,hg,c,scan,ctrl⟩:=loop_mk_scan ma sp ap
  have all:=execute_sequence _ _ _ _ _ _ _ ea ha eg
  have hh:=halted_sequence (NLARootPenaltyParameters.guarded code) loopScanProgram g hg
  let v:=relocateState (NLARootPenaltyParameters.guarded code).length g
  have fr : Frame a v:=⟨scan.frame.old_memory,scan.frame.grows,scan.frame.ports⟩
  have last : LoopScan p a r v:=⟨scan.dimension,scan.raw_dimension,scan.raw_bad,scan.threshold,scan.spans,
    scan.right_inverse,scan.left_inverse,scan.injective,scan.scores,scan.score_norm,scan.energies,fr⟩
  have cp : LoopCheckpoint p base (j+1) v:=⟨a,r,B,E,ma,h,well,last,ctrl.delta,ctrl.radius,ctrl.level⟩
  refine ⟨u,v,r,?_,hh,c,cp⟩
  simpa only [loopBody,v,show t+11=5+1+t+1+4 by omega] using all

theorem terminating_terminal_machine {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState} {code : Program}
    (seed : TerminalSeed p A base) (small : p.n<1048576) (cp : LoopCheckpoint p base j s) (pc : s.pc=0)
    (advance : ∀ (k : ℕ) (v : MachineState),LoopCheckpoint p base k v → v.indices 114013≠0 →
      ∃ (t : ℕ) (g : MachineState) (trial proxy : CMatrix p.n),
        execute code t {v with pc:=0}=some g ∧ Halted code g ∧ Materialized p trial proxy g ∧
        StoredSpans p.n g.indices ∧ InstalledNorms p g ∧ TerminalLedger p base (k+1) ⟨physicalB p.n g,physicalE p.n g⟩) :
    ∃ (t : ℕ) (f : MachineState),execute (NLARootTerminalLoop.program (loopBody code)) t s=some f ∧
      Halted (NLARootTerminalLoop.program (loopBody code)) f ∧ CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f) := by
  have lt:=loop_checkpoint_bound seed cp
  apply NLARootTerminalLoop.finite_execution (loopBody code) (T p) (LoopCheckpoint p base) _ (fun k u h=>loop_checkpoint_bound seed h)
    (fun k u h z=>loop_checkpoint_done (loopBody code) seed small h z) _ (T p-j) j s (by omega) pc cp
  intro k u h bad
  let ready:=NLARootTerminalLoop.ready u
  have hr:=loop_checkpoint_ready h
  have nz : ready.indices 114013≠0:=by simpa [ready,NLARootTerminalLoop.ready,Function.update_apply] using bad
  obtain ⟨t,g,B,E,eg,hg,mat,sp,well,ledger⟩:=advance k ready hr nz
  obtain ⟨_,_,_,_,_,_,_,_,params⟩:=hr.witness
  obtain ⟨v,f,_,ex,hf,_,cp'⟩:=advance_and_scan eg hg params mat sp well ledger
  exact ⟨_,f,ex,hf,loop_checkpoint_ready cp'⟩

#print axioms terminating_terminal_machine
end NLARootTerminalContinuation
end
