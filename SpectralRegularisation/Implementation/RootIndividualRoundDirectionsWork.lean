module

public import SpectralRegularisation.Implementation.RootIndividualRoundObservationWork
public import SpectralRegularisation.Implementation.RootSecondSelectedDirectionsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootTerminalContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence
  NLAIndividualAllocatedDirectionsExecution

def roundDirections : Program := sequenceProgram secondSelector NLARootRecurrentDirection.code

theorem observed_directions {p : Parameters} {A base : CMatrix p.n} {j : ℕ}
    {b r f : MachineState} (obs : RoundObservation p A base j b r f) :
    ∃ (d k : ℕ) (g : MachineState),
      execute NLARootRecurrentDirection.code d {f with pc:=0}=some g ∧
      Halted NLARootRecurrentDirection.code g ∧ d≤5+20000*(p.n+1)^2 ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      (∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
        (NLAIndividualReferenceSelector.weight r i.val:ℝ)) := by
  have vals := read_after_selector obs.frame obs.live
  have nd := (obs.frame.ports 0 (by decide)).trans obs.dimension
  exact NLARootRecurrentDirection.from_raw_weights r f nd p.order obs.result (frame_spans obs.frame obs.live)
    (by rw [vals.2.2.1,vals.2.2.2.1]; exact obs.right_inverse)
    (by rw [vals.2.2.1,vals.2.2.2.1]; exact obs.left_inverse)

theorem scan_and_fit_round {p : Parameters} {A base trial proxy : CMatrix p.n} {j : ℕ}
    (b : MachineState) (seed : TerminalSeed p A base)
    (ledger : TerminalLedger p base j ⟨physicalB p.n b,physicalE p.n b⟩)
    (m : Materialized p trial proxy b) (live : NLARootReferenceContinuation.StoredSpans p.n b.indices) (normalized : InstalledNorms p b)
    (rad : b.registers 114000 = p.radius) (thr : b.registers 114001 = if p.n<1048576 then Qterm p else Q p)
    (mode : b.indices 114004 = if p.n<1048576 then 0 else paperM p.n p.depth) :
    ∃ (v d k : ℕ) (r f g : MachineState), execute secondSelector v {b with pc:=0}=some f ∧
      Halted secondSelector f ∧ execute roundDirections (v+1+d) {b with pc:=0}=some g ∧ Halted roundDirections g ∧
      v≤10+1000*(p.n+1)^2+1000*((p.n+1)^2+(p.n+1)*(NLAIndividualReferenceSelector.depth r+1)) ∧
      d≤5+20000*(p.n+1)^2 ∧ RoundObservation p A base j b r f ∧
      NLAIndividualAllocatedDirections.Result (NLARootRecurrentDirection.input f) g k ∧
      (∀ i : Fin ((NLARootRecurrentDirection.input f).indices 0),inputWeights (NLARootRecurrentDirection.input f) i=
        (NLAIndividualReferenceSelector.weight r i.val:ℝ)) := by
  obtain ⟨v,r,f,ev,hv,vc,obs,_⟩ := observe_round b seed ledger m live normalized rad thr mode
  obtain ⟨d,k,g,ed,hd,dc,res,weights⟩ := observed_directions obs
  exact ⟨v,d,k,r,f,_,ev,hv,execute_sequence _ _ _ _ _ _ _ ev hv ed,
    halted_sequence _ _ _ hd,vc,dc,obs,res.pc_transfer _,weights⟩

end NLARootIndividualReference
end
