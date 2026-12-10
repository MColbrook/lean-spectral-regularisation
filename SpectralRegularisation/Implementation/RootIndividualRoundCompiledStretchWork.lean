module

public import SpectralRegularisation.Implementation.RootIndividualRoundCheckpointWork
public import SpectralRegularisation.Implementation.RootIndividualRoundNextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator

def individualBody {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (individualRoundProgram sch be) roundLookahead

def individualStretch {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram roundLookahead (NLARootIndividualLoop.program (individualBody sch be))

theorem individual_body_advances {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (acc : accelerated p) (h : IndividualCheckpoint p A base j s) (one : s.indices 114016=1) :
    ∃ (t : ℕ) (f : MachineState), execute (individualBody sch be) t (NLARootIndividualLoop.ready s)=some f ∧
      Halted (individualBody sch be) f ∧ IndividualCheckpoint p A base (j+1) (NLARootIndividualLoop.ready f) := by
  let input:=NLARootIndividualLoop.ready s
  have inv : IndividualCheckpoint p A base j input:=checkpoint_registers h 0 1
  have word : input.indices 114016=1 := by simpa [input,NLARootIndividualLoop.ready] using one
  obtain ⟨_,r,f,_,_,obs,step⟩:=individual_round_next sch hq be adopt acc inv.stored inv.controls
  obtain ⟨t,a,ea,ha,hs,cs,_⟩:=step ((checkpoint_flag inv obs).symm.trans word)
  obtain ⟨u,last,eu,hu,checkpoint⟩:=create_individual_checkpoint hs cs
  exact ⟨t+1+u,_,execute_sequence _ _ _ _ _ _ _ ea ha eu,halted_sequence _ _ _ hu,checkpoint_registers checkpoint 0 1⟩

/-- A single finite piece of code executes arbitrarily many consecutive
individual updates and stops at the first other dispatch. Its bound on the
number of updates is a consequence of the invariant. -/
theorem compiled_individual_stretch {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (acc : accelerated p) (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (t k : ℕ) (last : MachineState), execute (individualStretch sch be) t {b with pc:=0}=some last ∧
      Halted (individualStretch sch be) last ∧ k<T p ∧ IndividualCheckpoint p A base k last ∧ last.indices 114016≠1 := by
  obtain ⟨u,s,es,hs,initial⟩:=create_individual_checkpoint h ctl
  have start : IndividualCheckpoint p A base j {s with pc:=0}:=by
    simpa only [Function.update_eq_self] using checkpoint_registers initial 0 (s.indices 6)
  let P:=individualBody sch be
  let Done (f : MachineState):=∃ k : ℕ,k<T p ∧ IndividualCheckpoint p A base k f ∧ f.indices 114016≠1
  have cap (k : ℕ) (s : MachineState) (x : IndividualCheckpoint p A base k s) : k<T p :=
    terminal_ledger_length x.stored.seed x.stored.ledger
  have stop (k : ℕ) (a : MachineState) (x : IndividualCheckpoint p A base k a) (flag : a.indices 114016≠1) :
      Done (NLARootIndividualLoop.exitState P a) := by
    refine ⟨k,cap k a x,checkpoint_registers x (4+P.length) 1,?_⟩
    simpa [NLARootIndividualLoop.exitState,NLARootIndividualLoop.ready] using flag
  have lim:=cap j _ start
  obtain ⟨v,f,ef,hf,k,small,final,flag⟩:=NLARootIndividualLoop.finite_execution P (T p)
    (IndividualCheckpoint p A base) Done cap stop (fun _ _ x=>individual_body_advances sch hq be adopt acc x)
    (T p-j) j {s with pc:=0} (by omega) rfl start
  have changed:=checkpoint_registers final (roundLookahead.length+f.pc) (f.indices 6)
  simp only [Function.update_eq_self] at changed
  exact ⟨u+1+v,k,_,execute_sequence _ _ _ _ _ _ _ es hs ef,halted_sequence _ _ _ hf,small,changed,flag⟩

end NLARootIndividualReference
end
