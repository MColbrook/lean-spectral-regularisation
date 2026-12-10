module

public import SpectralRegularisation.Implementation.RootIndividualRoundUniformClockWork
public import SpectralRegularisation.Implementation.RootIndividualRoundPricedLookaheadWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLARootRecurrentSelector NLARootTerminalClock
  NLARootTerminalContinuation NLARootReferenceContinuation NLARootGeneralGenerator
  NLARootTerminalCompact NLABalancedRecoveryStageSequence

def compactedBodyCoefficient (q R : ℕ) (be : UniformBackend) (C : ℝ) : ℝ :=
  correctedStepCoefficient q R be C+3001000

theorem compacted_body_coefficient_positive (q R : ℕ) (be : UniformBackend) (C : ℝ) :
    0<compactedBodyCoefficient q R be C := by
  have:=corrected_step_coefficient_positive q R be C
  unfold compactedBodyCoefficient
  linarith

/-- Charge the actual control guards, corrected step, lookahead and array
compaction, while re-establishing the checkpoint and compact layout. -/
theorem compacted_body_uniform_clock {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (acc : accelerated p) (h : IndividualCheckpoint p A base j s) (lay : Layout p.n s)
    (one : s.indices 114016=1) :
    ∃ (ticks : ℕ) (f : MachineState),execute (compactedIndividualBody sch be) ticks
        (NLARootIndividualLoop.ready s)=some f ∧ Halted (compactedIndividualBody sch be) f ∧
      IndividualCheckpoint p A base (j+1) (NLARootIndividualLoop.ready f) ∧ Layout p.n f ∧
      (ticks:ℝ)≤compactedBodyCoefficient q R be C*((p.n:ℝ)+1)^2*(p.L:ℝ)^11 := by
  let input:=NLARootIndividualLoop.ready s
  have cp : IndividualCheckpoint p A base j input:=checkpoint_registers h 0 1
  have il : Layout p.n input:=compact_layout_registers lay 0 1
  have word : input.indices 114016=1:=by simpa [input,NLARootIndividualLoop.ready] using one
  obtain ⟨v,r,scan,ev,hv,obs,vc,_⟩:=compacted_round_scan cp.stored cp.controls il
  have flag : scan.indices 114016=1:=(checkpoint_flag cp obs).symm.trans word
  obtain ⟨t,last,et,ht,stored,ct⟩:=compacted_corrected_step_clock sch hq be adopt cp.stored cp.controls
    il obs flag acc ev hv vc
  obtain ⟨out,eo,ho,controls,mem,ix⟩:=keep_round_controls (roundCorrected sch be) input last t cp.controls et ht
  have next:=stored_round_frame stored mem ix
  obtain ⟨u,b,eb,hb,cb,cu⟩:=create_priced_checkpoint next controls
  obtain ⟨c,final,ec,hc,cc,layout,finalCP,_,_⟩:=compact_individual_checkpoint cb
  have first:=execute_sequence _ _ _ _ _ _ _ eo ho eb
  have firstH:=halted_sequence (individualRoundProgram sch be) roundLookahead b hb
  have whole:=execute_sequence _ _ _ _ _ _ _ first firstH ec
  have wholeH:=halted_sequence (individualBody sch be) compact final hc
  have shifted:=checkpoint_registers finalCP ((individualBody sch be).length+final.pc) (final.indices 6)
  simp only [Function.update_eq_self] at shifted
  have finalInv:=checkpoint_registers shifted 0 1
  let B:=((p.n:ℝ)+1)^2*(p.L:ℝ)^11
  have tB : (t:ℝ)≤correctedStepCoefficient q R be C*B:=by simpa only [B,mul_assoc] using ct
  have lp : p.L≤p.L^11:=by simpa only [pow_one] using Nat.pow_le_pow_right p.level_positive (by decide : 1≤11)
  have uNat:=cu.trans (Nat.mul_le_mul_left (3000027*(p.n+1)^2) lp)
  have uB : (u:ℝ)≤3000027*B:=by
    have bound : (u:ℝ)≤3000027*((p.n:ℝ)+1)^2*(p.L:ℝ)^11:=by exact_mod_cast uNat
    simpa only [B,mul_assoc] using bound
  have cCap : c≤300*(p.n+1)^2:=by
    dsimp only [compactEnd,squareWords,vectorWords] at cc
    nlinarith only [cc,Nat.zero_le p.n]
  have cNat:=cCap.trans (Nat.le_mul_of_pos_right (300*(p.n+1)^2) (one_le_pow₀ p.level_positive : 1≤p.L^11))
  have cB : (c:ℝ)≤300*B:=by
    have bound : (c:ℝ)≤300*((p.n:ℝ)+1)^2*(p.L:ℝ)^11:=by exact_mod_cast cNat
    simpa only [B,mul_assoc] using bound
  have unit : (1:ℝ)≤B:=by
    have n : 1≤(p.n+1)^2:=one_le_pow₀ (by omega)
    have l : 1≤p.L^11:=one_le_pow₀ p.level_positive
    have natBound : 1≤(p.n+1)^2*p.L^11:=by simpa only [Nat.one_mul] using Nat.mul_le_mul n l
    dsimp only [B]
    exact_mod_cast natBound
  have cost : ((t+22+1+u+1+c:ℕ):ℝ)≤compactedBodyCoefficient q R be C*B:=by
    push_cast
    unfold compactedBodyCoefficient
    nlinarith only [tB,uB,cB,unit]
  exact ⟨t+22+1+u+1+c,_,whole,wholeH,finalInv,{layout with},by simpa only [B,mul_assoc] using cost⟩

end NLARootIndividualReference
end
