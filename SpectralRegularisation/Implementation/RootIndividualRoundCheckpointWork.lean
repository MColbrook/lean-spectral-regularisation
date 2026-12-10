module

public import SpectralRegularisation.Implementation.RootIndividualRoundLookaheadStoredWork
public import SpectralRegularisation.Implementation.RootIndividualRoundLoopFiniteWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation

structure IndividualCheckpoint (p : Parameters) (A base : CMatrix p.n) (j : ℕ) (s : MachineState) : Prop where
  stored : StoredRound p A base j s
  controls : RoundControls p s
  prediction : ∃ b r f, RoundObservation p A base j b r f ∧ s.indices 114016=f.indices 114016 ∧
    physicalX p.n s=physicalX p.n b ∧ physicalW p.n s=physicalW p.n b ∧ physicalValues p.n s=physicalValues p.n b

theorem create_individual_checkpoint {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (h : StoredRound p A base j s) (ctl : RoundControls p s) :
    ∃ (u : ℕ) (out : MachineState), execute roundLookahead u {s with pc:=0}=some out ∧ Halted roundLookahead out ∧
      IndividualCheckpoint p A base j out := by
  obtain ⟨v,r,f,out,eo,ho,next,controls,obs,flag,_,X,W,V⟩:=lookahead_stored h ctl
  exact ⟨_,out,eo,ho,next,controls,_,r,f,obs,flag,X,W,V⟩

theorem checkpoint_flag {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s r f : MachineState}
    (h : IndividualCheckpoint p A base j s) (scanned : RoundObservation p A base j s r f) :
    s.indices 114016=f.indices 114016 := by
  obtain ⟨_,_,_,pred,flag,X,W,V⟩:=h.prediction
  exact flag.trans (observed_decision_stable pred scanned X.symm W.symm V.symm).1

theorem checkpoint_registers {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (h : IndividualCheckpoint p A base j s) (pc scratch : ℕ) :
    IndividualCheckpoint p A base j {s with pc:=pc, indices:=Function.update s.indices 6 scratch} := by
  let out:={s with pc:=pc, indices:=Function.update s.indices 6 scratch}
  have ix (i : ℕ) (ne : i≠6) : out.indices i=s.indices i := Function.update_of_ne ne _ _
  have low (i : ℕ) (hi : i ∈ [0,31,120001,120002,120003,120004,118000]) : out.indices i=s.indices i := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    exact ix i (by omega)
  have ctl : RoundControls p out :=
    ⟨(ix _ (by decide)).trans h.controls.level,h.controls.radius,h.controls.delta,h.controls.scanRadius,
      h.controls.threshold,(ix _ (by decide)).trans h.controls.allowance⟩
  obtain ⟨b,r,f,hp,flag,X,W,V⟩:=h.prediction
  refine ⟨stored_round_frame h.stored rfl low,ctl,b,r,f,hp,(ix _ (by decide)).trans flag,?_,?_,?_⟩
  · change physicalX p.n out=physicalX p.n b
    unfold physicalX; rw [ix 120002 (by decide)]; exact X
  · change physicalW p.n out=physicalW p.n b
    unfold physicalW; rw [ix 120003 (by decide)]; exact W
  · change physicalValues p.n out=physicalValues p.n b
    unfold physicalValues; rw [ix 120004 (by decide)]; exact V

end NLARootIndividualReference
end
