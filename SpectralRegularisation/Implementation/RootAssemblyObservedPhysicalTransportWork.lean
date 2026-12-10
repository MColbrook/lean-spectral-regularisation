module

public import SpectralRegularisation.Implementation.RootAssemblyObservedReturnAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyObservedShiftFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyParentShiftAccessWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild NLARootTerminalContinuation
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin
  NLARootAssemblyPrivateArena NLARootAssemblyPrivateDescent NLARootAssemblyPrivateReturn
open scoped Matrix.Norms.L2Operator
/-- The physical parent computes a separation radius and a shift from the
eigenvalues that its checked child solver actually returned, compared against
precisely the retained eigenvalues of this corrected rescan. -/
theorem corrected_parent_shift_transport {p:Parameters} {A base:CMatrix p.n} {j scanTime:ℕ} {b r sel:MachineState}
    (h:RoundObservation p A base j b r sel) (ctl:RoundControls p b)
    (scan:execute secondSelector scanTime {b with pc:=0}=some sel)
    (bad:0<sel.indices 114013) (d a:ℕ) (order:d=sel.indices 114013)
    (f:MachineState) (off:f.indices 0=a) (stride:f.indices 2=4) (carry:Carried p.n sel (viewpoint a f)):
    ∃ (v:ℕ) (out:MachineState),execute (instructions 0 0 parentShift) (3*v) {f with pc:=0}=some out ∧
      Halted (instructions 0 0 parentShift) out ∧ v≤19700*(p.n+1)^3+3 ∧ Transport a f out ∧ (viewpoint a out).registers 114001=(viewpoint a f).registers 114001 ∧
      let z:ℂ:=⟨out.registers (bank 0 8),out.registers (bank 0 13)⟩
      ‖z‖<p.delta/1024 ∧ ∀ i:Fin p.n,scoreWord sel i≤(sel.registers 114001)^2 →
      ∀ k:Fin d,p.delta/1048576*max (1/(p.n:ℝ)) (NLASpectralBounds.nearestGap (nodes p.n sel) i/Real.sqrt d)≤
        ‖nodes p.n sel i-(2*(response 0 a d f).eigenvalues k+z)‖ :=by
  obtain ⟨v,result,ev,hv,cv,low,hi,value⟩:=shifted_current_reference_framed h ctl scan bad carry
  obtain ⟨out,er,hr,sim,_⟩:=run_private 0 a parentShift (viewpoint a f) {f with pc:=0} result v
    (viewpoint_sim a f off stride) ev hv
  have rz:Complex.mk (out.registers (bank 0 8)) (out.registers (bank 0 13))=⟨result.registers 8,result.registers 13⟩:=
    congrArg₂ Complex.mk (sim.regs 8) (sim.regs 13)
  have read:ValidShift (restored (viewpoint a f)) (viewpoint a out):=by
    unfold ValidShift at value ⊢
    change ‖Complex.mk (out.registers (bank 0 8)) (out.registers (bank 0 13))‖<_ ∧ _
    rw [rz]
    simpa only [viewpoint,rz] using value
  have sp:=(frame_spans h.frame h.live).nodes
  have realShift:=valid_meaning sel f out a d carry order sp read
  rw [(rescan_parameter_words ctl scan).1] at realShift
  have trans:Transport a f out:=by
    refine ⟨?_,sim.stride,?_,?_⟩
    · simpa only [Fin.val_zero,Nat.add_zero] using sim.offset
    · intro i big avoid;exact (sim.idx i).trans (hi i big avoid).1
    · intro i below
      change out.memory (a+4*i)=(viewpoint a f).memory i
      simpa only [Fin.val_zero,Nat.add_zero] using (sim.memory i).trans (low i below)
  exact ⟨v,out,er,hr,cv,trans,(sim.regs _).trans (hi 114001 (by decide) (by decide)).2,realShift⟩
end NLARootIndividualReference
end
