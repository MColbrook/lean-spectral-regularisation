module

public import SpectralRegularisation.Implementation.RootTerminalSecondReturnWork
public import SpectralRegularisation.Implementation.RootRecurrentSelectorFrameWork
public import SpectralRegularisation.Implementation.RootReselectFinalArraysWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1500
namespace NLARootTerminalContinuation
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootRecurrentSelector NLARootSelectorParameters
  NLABalancedRecoveryStageSequence NLARootReferenceContinuation NLARootIndividualReference
open scoped Matrix.Norms.L2Operator

theorem terminal_rescan_final {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R)
    (be : UniformBackend) {p : Parameters} {A B E : CMatrix p.n} {s b ready f : MachineState}
    {u v : ℕ} (h : TerminalRescan p A B E b ready f)
    (eb : execute (guarded (referenceProgram sch be)) u {s with pc:=0}=some b)
    (hb : Halted (guarded (referenceProgram sch be)) b)
    (ef : execute (rescanProgram sch be) (u+1+v) {s with pc:=0}=some f)
    (hf : Halted (rescanProgram sch be) f) :
    Frame b f ∧ (f.indices 114013=0 → CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f)) := by
  let m:=h.installed.materialized
  let spans:=h.installed.spans
  obtain ⟨j,r,last,ex,halt,_⟩:=physical_selection b p.n m.dimension p.order spans m.left_inverse
  have sel:=selector_frame m.dimension p.order spans m.left_inverse ex halt
  have join:=execute_sequence _ _ _ _ _ _ _ eb hb ex
  have joinedH:=halted_sequence (guarded (referenceProgram sch be)) secondSelector last halt
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ef join hf joinedH).2
  have frame : Frame b f:=by rw [eq];exact {sel with}
  refine ⟨frame,?_⟩
  intro zero
  have out:=terminal_zero_correct h zero
  obtain ⟨bb,_,xx,ww,vv⟩:=read_after_selector frame spans
  simpa only [referenceOutput,bb,xx,ww,vv] using out
end NLARootTerminalContinuation
end
