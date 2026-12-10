module

public import SpectralRegularisation.Implementation.RootTerminalLoopControlsWork
public import SpectralRegularisation.Implementation.RootTerminalLoopSpectrumWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

def loopSettings : Program :=
  [.copy 114000 106180 1,.literal 114001 4096 2,.div 114001 114001 106180 3,.halt]

def loopSettingsState (s : MachineState) : MachineState :=
  let regs:=Function.update s.registers 114000 (s.registers 106180)
  {s with pc:=3,registers:=Function.update regs 114001 ((4096:ℝ)/(s.registers 106180))}

def loopScanProgram : Program :=
  sequenceProgram loopSettings (NLARootPenaltyParameters.guarded secondSelector)

theorem loop_settings_execution {p : Parameters} {s : MachineState} (h : LoopControls p s) :
    execute loopSettings 3 {s with pc:=0}=some (loopSettingsState s) ∧ Halted loopSettings (loopSettingsState s) ∧
    LoopControls p (loopSettingsState s) ∧ (loopSettingsState s).registers 114001=Qterm p := by
  classical
  have rad : s.registers 106180≠0:=h.radius.trans_ne p.radius_positive.ne'
  refine ⟨?_,rfl,⟨?_,?_,h.level⟩,?_⟩
  · simp [execute,step,loopSettings,loopSettingsState,Function.update_apply,rad,Function.update_idem]
  · simpa [loopSettingsState,Function.update_apply] using h.delta
  · simpa [loopSettingsState,Function.update_apply] using h.radius
  · simp [loopSettingsState,Function.update_apply,Qterm,h.radius]
    <;> norm_num

theorem loop_mk_scan {p : Parameters} {trial proxy : CMatrix p.n} {s : MachineState}
    (m : Materialized p trial proxy s) (spans : StoredSpans p.n s.indices) (params : LoopControls p s) :
    ∃ (t : ℕ) (r u : MachineState),execute loopScanProgram t {s with pc:=0}=some u ∧ Halted loopScanProgram u ∧
      t≤25+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(depth r+1)) ∧ LoopScan p s r u ∧ LoopControls p u := by
  let a:=loopSettingsState s
  obtain ⟨e,h,c,th⟩:=loop_settings_execution params
  have ma : Materialized p trial proxy a:={m with}
  obtain ⟨t,r,u,ex,halt,cost,scan,ctrl⟩:=loop_scan_with_controls ma spans th c
  have full:=execute_sequence _ _ _ _ _ _ _ e h ex
  have hh:=halted_sequence loopSettings (NLARootPenaltyParameters.guarded secondSelector) u halt
  let v:=relocateState loopSettings.length u
  have frame : Frame s v:=⟨scan.frame.old_memory,scan.frame.grows,scan.frame.ports⟩
  have sr : LoopScan p s r v:=⟨scan.dimension,scan.raw_dimension,scan.raw_bad,scan.threshold,scan.spans,
    scan.right_inverse,scan.left_inverse,scan.injective,scan.scores,scan.score_norm,scan.energies,frame⟩
  have vc : LoopControls p v:=⟨ctrl.delta,ctrl.radius,ctrl.level⟩
  exact ⟨_,r,v,full,hh,by omega,sr,vc⟩
#print axioms loop_mk_scan
end NLARootTerminalContinuation
end
