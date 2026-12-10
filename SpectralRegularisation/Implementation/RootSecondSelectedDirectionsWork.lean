module

public import SpectralRegularisation.Implementation.RootReselectFinalArraysWork
public import SpectralRegularisation.Implementation.RootRecurrentIndividualDirectionsWork

@[expose] public section

/-! The second raw test reads the corrected reference. Its actual weight table
can be used directly by the ordinary-word individual direction program. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootGeneralGenerator NLARootRecurrentSelector
  NLABalancedRecoveryStageSequence NLARootReferenceContinuation NLAIndividualAllocatedDirectionsExecution

def nextDirections {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (reselectProgram sch be) NLARootRecurrentDirection.code

theorem next_directions {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend)
    {p : Parameters} {A : CMatrix p.n} {dir b ready f : MachineState} {z : ℂ} {u v : ℕ}
    (h : SelectedAgain p A dir z b ready f)
    (eb : execute (NLARootSelectorParameters.guarded (installedProgram sch be)) u {dir with pc:=0}=some b)
    (hb : Halted (NLARootSelectorParameters.guarded (installedProgram sch be)) b)
    (ef : execute (reselectProgram sch be) (u+1+v) {dir with pc:=0}=some f)
    (hf : Halted (reselectProgram sch be) f) :
    ∃ (t k : ℕ) (g : MachineState),execute (nextDirections sch be) (u+1+v+1+t) {dir with pc:=0}=some g ∧
      Halted (nextDirections sch be) g ∧ t≤5+20000*(p.n+1)^2 ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      (∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
        (NLAIndividualReferenceSelector.weight ready i.val:ℝ)) ∧ Frame b f := by
  have frame := (reselect_final sch be h eb hb ef hf).1
  have ref := h.installed.1
  have spans := h.installed.2.1
  have vals := read_after_selector frame spans
  have nd := (frame.ports 0 (by decide)).trans ref.dimension
  obtain ⟨t,k,g,ex,halt,cost,res,w⟩:=NLARootRecurrentDirection.from_raw_weights ready f nd p.order
    h.output (frame_spans frame spans) (by rw [vals.2.2.1,vals.2.2.2.1];exact ref.right_inverse)
    (by rw [vals.2.2.1,vals.2.2.2.1];exact ref.left_inverse)
  exact ⟨t,k,_,execute_sequence _ _ _ _ _ _ _ ef hf ex,halted_sequence _ _ _ halt,cost,res.pc_transfer _,w,frame⟩
end NLARootIndividualReference
end
