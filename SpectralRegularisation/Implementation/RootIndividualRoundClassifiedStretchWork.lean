module

public import SpectralRegularisation.Implementation.RootIndividualRoundExitKindWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootTerminalContinuation NLARootGeneralGenerator NLAExternalUniformMatrixBackend
  NLAIndividualReferenceSelector NLABalancedRecoveryStageSequence
open scoped Matrix.Norms.L2Operator

attribute [local irreducible] individualStretch secondSelector

theorem classified_stretch_run {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (acc : accelerated p) (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (t k v : ℕ) (last ready scan : MachineState),
      execute (individualStretch sch be) t {b with pc:=0}=some last ∧ IndividualCheckpoint p A base k last ∧
      execute secondSelector v {last with pc:=0}=some scan ∧ RoundObservation p A base k last ready scan ∧
      execute (scanAfterStretch sch be) (t+1+v) {b with pc:=0}=some (relocateState (individualStretch sch be).length scan) ∧
      Halted (scanAfterStretch sch be) (relocateState (individualStretch sch be).length scan) ∧
      ((scan.indices 114016=0 ∧ scan.indices 114013≤paperM p.n p.depth ∧
        p.n-paperM p.n p.depth≤(retainedAfterScan ready).length ∧
        (∀ i : Fin p.n, i.val∈retainedAfterScan ready →
          ‖basisProjector (physicalX p.n last) (physicalW p.n last) i‖≤Q p*NLASpectralBounds.nearestGap (physicalValues p.n last) i)) ∨
       (scan.indices 114016=2 ∧ paperM p.n p.depth < scan.indices 114013 ∧ totalWeight ready < p.n)) := by
  obtain ⟨t,k,last,ex,hx,_,cp,stop⟩:=compiled_individual_stretch sch hq be adopt acc h ctl
  obtain ⟨v,r,f,ev,hv,_,obs⟩:=scan_stored_round cp.stored cp.controls
  have word:=checkpoint_flag cp obs
  have stopped : f.indices 114016≠1:=word ▸ stop
  rcases classified_individual_exit obs acc stopped with ⟨zero,count,_,number,good⟩|batch
  · exact ⟨t,k,v,last,r,f,ex,cp,ev,obs,execute_sequence _ _ _ _ _ _ _ ex hx ev,halted_sequence _ _ _ hv,
      Or.inl ⟨zero,count,number,good⟩⟩
  · exact ⟨t,k,v,last,r,f,ex,cp,ev,obs,execute_sequence _ _ _ _ _ _ _ ex hx ev,halted_sequence _ _ _ hv,
      Or.inr batch⟩

end NLARootIndividualReference
end
