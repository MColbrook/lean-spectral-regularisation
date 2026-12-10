module

public import SpectralRegularisation.Implementation.RootAssemblyMixedReferenceDispatchWork
public import SpectralRegularisation.Implementation.RootIndividualCompactedBodyUniformClockWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedGainWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedTariffFromGainsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference
  NLARootTerminalCompact NLARootLocalStagePotential NLARootGeneralGenerator NLAExternalUniformMatrixBackend

theorem frame_individual_checkpoint {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s:MachineState}
    (h:IndividualCheckpoint p A base j s) (lay:Layout p.n s) (pc:ℕ):
    IndividualCheckpoint p A base j (frame s pc) ∧ Layout p.n (frame s pc) := by
  obtain ⟨b,r,f,obs,flag,X,W,V⟩:=h.prediction
  have ports(k:ℕ)(hk:k∈[0,31,120001,120002,120003,120004,118000]): (frame s pc).indices k=s.indices k:=by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  have stored:=stored_round_frame h.stored (s:=frame s pc) rfl ports
  exact ⟨⟨stored,⟨h.controls.level,h.controls.radius,h.controls.delta,h.controls.scanRadius,h.controls.threshold,h.controls.allowance⟩,
    b,r,f,obs,flag,X,W,V⟩,⟨lay.dimension,lay.proxy,lay.right,lay.inverse,lay.nodes,lay.current,lay.front⟩⟩

def setIndividual : Program := [.indexLiteral 6 1 1,.halt]
def individualAction {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (be:UniformBackend) := sequenceProgram setIndividual (compactedIndividualBody sch be)
def individualBill (q R:ℕ) (be:UniformBackend) (C:ℝ) (p:Parameters):ℝ :=
  compactedBodyCoefficient q R be C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11+8

theorem charged_individual_branch {q R:ℕ} (sch:NLAFixedRankMatrix.Scheme q R) (hq:2≤q)
    (be:UniformBackend) {C:ℝ} (adopt:FastRetainedAdoption sch C) (batch:Program) {p:Parameters}
    {A base:CMatrix p.n} {j:ℕ} {s:MachineState} (acc:accelerated p) (cp:IndividualCheckpoint p A base j s)
    (lay:Layout p.n s) (flag:s.indices 114016=1):
    ∃ ticks f,execute (branchProgram batch (individualAction sch be)) ticks (frame s 0)=some f ∧ Halted (branchProgram batch (individualAction sch be)) f ∧
      IndividualCheckpoint p A base (j+1) f ∧ Layout p.n f ∧
      stateEnergy p s+(p.n:ℝ)/100≤stateEnergy p f ∧ (ticks:ℝ)+5 ≤ individualBill q R be C p := by
  let c:=frame s 0
  obtain ⟨ck,l⟩:=frame_individual_checkpoint cp lay 0
  have one:c.indices 114016=1:=flag
  obtain ⟨u,a,run,hh,next,layout,time⟩:=compacted_body_uniform_clock sch hq be adopt acc ck l one
  have g:=compacted_individual_body_gain sch hq be adopt acc ck one run hh
  let r:MachineState:={NLARootIndividualLoop.ready c with pc:=1}
  have e:execute setIndividual 1 c=some r:=by simp [c,frame,setIndividual,r,NLARootIndividualLoop.ready,execute,step]
  have h:Halted setIndividual r:=by simp [Halted,setIndividual,r]
  have body:execute (individualAction sch be) (1+1+u) c=some (relocateState setIndividual.length a):=
    execute_sequence _ _ _ _ _ _ _ e h run
  have stop:Halted (individualAction sch be) (relocateState setIndividual.length a):=halted_sequence _ _ _ hh
  obtain ⟨ex,hx⟩:=apply_true_individual batch (individualAction sch be) s _ _ flag body stop
  let f:=relocateState (branchPrefix batch).length (relocateState setIndividual.length a)
  have cert:IndividualCheckpoint p A base (j+1) f:=by
    simpa [f,relocateState,NLARootIndividualLoop.ready,Function.update_eq_self] using
      checkpoint_registers next f.pc (a.indices 6)
  refine ⟨_,f,ex,hx,cert,⟨layout.dimension,layout.proxy,layout.right,layout.inverse,layout.nodes,layout.current,layout.front⟩,g,?_⟩
  unfold individualBill
  push_cast;linarith only [time]
end NLARootBatch.MixedReference
end
