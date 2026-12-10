module

public import SpectralRegularisation.Implementation.RootTerminalLoopScanWork
public import SpectralRegularisation.Implementation.RootGuardPenaltyParametersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootLiteralFirstSelection
  NLAUniformMatrixScheduler NLABalancedRecoveryStageSequence NLARootTerminalDirection
  NLARootIndividualReference NLAIndividualReferenceSelector NLARootRecurrentSelector
  NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

structure LoopControls (p : Parameters) (s : MachineState) : Prop where
  delta : s.registers 90000=p.delta
  radius : s.registers 106180=p.radius
  level : s.indices 91010=p.L

theorem loop_controls_ready {p : Parameters} {s : MachineState} (c : LoopControls p s) :
    LoopControls p (NLARootTerminalLoop.ready s) := by
  refine ⟨c.delta,c.radius,?_⟩
  simpa only [NLARootTerminalLoop.ready,Function.update_of_ne (by decide : (91010:ℕ)≠6)] using c.level

theorem loop_scan_protect {p : Parameters} {b r s f : MachineState} (h : LoopScan p b r s)
    (memory : f.memory=s.memory)
    (ports : ∀ i≤140000,i≠91010 → i≠107800 → f.indices i=s.indices i) : LoopScan p b r f := by
  refine ⟨(ports _ (by decide) (by decide) (by decide)).trans h.dimension,h.raw_dimension,
    (ports _ (by decide) (by decide) (by decide)).trans h.raw_bad,h.threshold,h.spans,h.right_inverse,
    h.left_inverse,h.injective,h.scores,?_,?_,?_⟩
  · intro j
    rw [memory,ports _ (by decide) (by decide) (by decide)]
    exact h.score_norm j
  · intro j
    rw [memory,ports 114002 (by decide) (by decide) (by decide),ports 114003 (by decide) (by decide) (by decide)]
    exact h.energies j
  · refine ⟨?_,?_,?_⟩
    · intro j hj
      change f.memory j=b.memory j
      rw [memory];exact h.frame.old_memory j hj
    · rw [ports 31 (by decide) (by decide) (by decide)]
      exact h.frame.grows
    · intro i hi
      have hk:=hi
      simp only [referencePort,List.mem_cons,List.not_mem_nil,or_false] at hk
      exact (ports i (by omega) (by omega) (by omega)).trans (h.frame.ports i hi)

theorem loop_scan_with_controls {p : Parameters} {trial proxy : CMatrix p.n} {b : MachineState}
    (m : Materialized p trial proxy b) (spans : StoredSpans p.n b.indices)
    (threshold : b.registers 114001=Qterm p) (params : LoopControls p b) :
    ∃ (t : ℕ) (r s : MachineState),
      execute (NLARootPenaltyParameters.guarded secondSelector) t {b with pc:=0}=some s ∧
      Halted (NLARootPenaltyParameters.guarded secondSelector) s ∧
      t ≤ 21+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(depth r+1)) ∧ LoopScan p b r s ∧ LoopControls p s := by
  obtain ⟨t,r,raw,ex,halt,cost,h⟩:=loop_scan_installed m spans threshold
  obtain ⟨s,es,hs,mem,hd,hr,hl,_,ix⟩:=NLARootPenaltyParameters.guarded_run secondSelector b raw t ex halt
  exact ⟨_,r,s,es,hs,by omega,loop_scan_protect h mem ix,hd.trans params.delta,hr.trans params.radius,hl.trans params.level⟩
end NLARootTerminalContinuation
end
