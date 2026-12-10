module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompiledStretchWork
public import SpectralRegularisation.Implementation.RootIndividualRoundReturnWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootGeneralGenerator
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation
  NLAExternalUniformMatrixBackend

def scanAfterStretch {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (individualStretch sch be) secondSelector

theorem scan_after_individual_stretch {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (acc : accelerated p) (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (t k v : ℕ) (last raw : MachineState), execute (individualStretch sch be) t {b with pc:=0}=some last ∧
      Halted (individualStretch sch be) last ∧ IndividualCheckpoint p A base k last ∧ k<T p ∧
      execute (scanAfterStretch sch be) (t+1+v) {b with pc:=0}=some raw ∧ Halted (scanAfterStretch sch be) raw ∧
      raw.indices 114016≠1 ∧ (raw.indices 114013=0 →
        CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A raw)) := by
  obtain ⟨t,k,last,ex,hx,limit,checkpoint,stop⟩:=compiled_individual_stretch sch hq be adopt acc h ctl
  obtain ⟨v,r,f,ev,hv,_,obs⟩:=scan_stored_round checkpoint.stored checkpoint.controls
  have flag:=checkpoint_flag checkpoint obs
  have stopped : f.indices 114016≠1:=flag ▸ stop
  refine ⟨t,k,v,last,_,ex,hx,checkpoint,limit,execute_sequence _ _ _ _ _ _ _ ex hx ev,
    halted_sequence _ _ _ hv,stopped,?_⟩
  intro zero
  exact (observed_zero_return obs zero : CorrectOutput A p.delta ((2:ℝ)^100) (referenceOutput p.n A f))

end NLARootIndividualReference
end
