module

public import SpectralRegularisation.Implementation.RootReselectInstalledWork
public import SpectralRegularisation.Implementation.RootRecurrentSelectorFrameWork
public import SpectralRegularisation.Implementation.RootCorrectAfterReselectionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 1500
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLARootSelectorParameters NLABalancedRecoveryStageSequence NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator

def referenceOutput (n : ℕ) (A : CMatrix n) (f : MachineState) : Output n :=
  ⟨physicalB n f-A,physicalValues n f,physicalX n f,physicalW n f⟩

theorem reselect_final {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R)
    (be : UniformBackend) {p : Parameters} {A : CMatrix p.n} {dir b ready f : MachineState} {z : ℂ}
    {u v : ℕ} (h : SelectedAgain p A dir z b ready f)
    (eb : execute (guarded (installedProgram sch be)) u {dir with pc:=0}=some b)
    (hb : Halted (guarded (installedProgram sch be)) b)
    (ef : execute (reselectProgram sch be) (u+1+v) {dir with pc:=0}=some f)
    (hf : Halted (reselectProgram sch be) f) :
    Frame b f ∧ (f.indices 114013=0 → CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f)) := by
  have ref:=h.installed.1
  have spans:=h.installed.2.1
  obtain ⟨j,r,last,ex,halt,_⟩:=physical_selection b p.n ref.dimension p.order spans ref.left_inverse
  have sel:=selector_frame ref.dimension p.order spans ref.left_inverse ex halt
  have join:=execute_sequence _ _ _ _ _ _ _ eb hb ex
  have joinedH:=halted_sequence (guarded (installedProgram sch be)) secondSelector last halt
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ef join hf joinedH).2
  have frame : Frame b f:=by rw [eq];exact {sel with}
  refine ⟨frame,?_⟩
  intro zero
  have output:=correct_after_zero_count A (physicalB p.n b) (physicalX p.n b) (physicalW p.n b)
    (physicalValues p.n b) h.output h.dimension h.threshold
    (lt_trans h.perturbation (by linarith only [p.delta_positive])) h.installed.2.2.2.1.le
    ref.left_inverse ref.right_inverse ref.diagonalization ref.injective h.scores zero
  obtain ⟨bb,ee,xx,ww,vv⟩:=read_after_selector frame spans
  simpa only [referenceOutput,bb,xx,ww,vv] using output

end NLARootIndividualReference
end
