module

public import SpectralRegularisation.Implementation.RootAssemblyMixedFrozenMarkerWork
public import SpectralRegularisation.Implementation.RootAssemblyMixedLoopFromBatchesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MixedReference
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference NLARootLocalStagePotential
  NLARootRecurrentSelector NLARootReferenceContinuation NLARootTerminalCompact

def ObservedRetained (p:Parameters) (A base:CMatrix p.n) (out:MachineState):Prop:=
  ∃ (j v:ℕ) (b ready selected:MachineState), RoundObservation p A base j b ready selected ∧ RoundControls p b ∧
    execute secondSelector v {b with pc:=0}=some selected ∧ Halted secondSelector selected ∧
    selected.indices 114016=0 ∧ ({out with pc:=0}:MachineState)={selected with pc:=0}

def scratchSetup:Program:=[.indexLiteral 180200 1 1,.indexLiteral 180201 3 2,.halt]
def finishSelect:=branchProgram [.halt] secondSelector
def finishMixed:=sequenceProgram scratchSetup finishSelect

theorem FrozenPayload.pc {p:Parameters} {A:CMatrix p.n} {s:MachineState} (h:FrozenPayload p A s) (pc:ℕ):
    FrozenPayload p A {s with pc:=pc}:=by
  obtain ⟨scores,flags,ins,pos,marked,count⟩:=h.words
  exact ⟨⟨scores,flags,⟨ins.dimension,ins.span,ins.close,ins.inverse,ins.diagonalization,ins.injective,ins.threshold,ins.scores,ins.count,ins.cap⟩,
    pos,marked,count⟩,h.tolerance,⟨h.spans.current,h.spans.right,h.spans.inverse,h.spans.nodes,h.spans.proxy⟩⟩

theorem finish_mixed_reference {p:Parameters} {A base:CMatrix p.n} (s:MachineState) (pc:s.pc=0)
    (endState:mixedExit p A base (FrozenPayload p A) s) :
    ∃ t f,execute finishMixed t s=some f ∧ Halted finishMixed f ∧ t≤3000000*(p.n+1)^2*p.L+4 ∧
      (ObservedRetained p A base f ∨ (FrozenPayload p A f ∧ f.indices 114016=3)) := by
  have ex:execute scratchSetup 2 s=some (frame s 2):=by simp [scratchSetup,frame,execute,step,pc]
  have hx:Halted scratchSetup (frame s 2):=by simp [scratchSetup,frame,Halted]
  let c:=frame s 0
  rcases endState with ⟨⟨j,cp,lay⟩,zero⟩|⟨payload,three⟩
  · obtain ⟨next,layout⟩:=frame_individual_checkpoint cp lay 0
    obtain ⟨v,r,g,run,halt,obs,bill,span⟩:=compacted_round_scan next.stored next.controls layout
    have flag:g.indices 114016=0:=(checkpoint_flag next obs).symm.trans zero
    obtain ⟨go,stop⟩:=branch_low [.halt] secondSelector c g v rfl (by change s.indices 114016≤1;omega) run halt
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hx go,halted_sequence _ _ _ stop,by omega,
      Or.inl ⟨j,v,c,r,g,obs,next.controls,run,halt,flag,rfl⟩⟩
  · have fc:FrozenPayload p A c:=payload.scratch 0 0
    have idle:execute [.halt] 0 {c with pc:=0}=some c:=rfl
    have ih:Halted [.halt] c:=by simp [c,frame,Halted]
    obtain ⟨go,stop⟩:=branch_high [.halt] secondSelector c c 0 rfl (by change 1<s.indices 114016;omega) idle ih
    refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ ex hx go,halted_sequence _ _ _ stop,by omega,Or.inr ⟨?_,three⟩⟩
    apply fc.pc
end NLARootBatch.MixedReference
end
