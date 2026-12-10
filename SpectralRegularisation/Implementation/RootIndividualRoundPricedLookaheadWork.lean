module

public import SpectralRegularisation.Implementation.RootIndividualRoundLookaheadStoredWork
public import SpectralRegularisation.Implementation.RootIndividualRoundScanCostWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCheckpointWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

/-- A look-ahead scan puts its dispatch in low index registers, rewinds the
scratch frontier, and yields a valid input for the selected branch. -/
theorem lookahead_stored_priced {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (v : ℕ) (r raw out : MachineState), execute roundLookahead (v+27) {b with pc:=0}=some out ∧
      Halted roundLookahead out ∧ StoredRound p A base j out ∧ RoundControls p out ∧
      RoundObservation p A base j b r raw ∧ out.indices 114016=raw.indices 114016 ∧
      out.indices 114013=raw.indices 114013 ∧ physicalX p.n out=physicalX p.n b ∧
      physicalW p.n out=physicalW p.n b ∧ physicalValues p.n out=physicalValues p.n b ∧
      v≤3000000*(p.n+1)^2*p.L := by
  obtain ⟨v,r,f,ev,hv,obs,cv⟩:=stored_scan_cost h ctl
  obtain ⟨out,eo,ho,ctl',mem,fr,ix⟩:=lookahead_code ctl ev hv
  have ports (i : ℕ) (hi : i ∈ [0,31,120001,120002,120003,120004,118000]) : out.indices i=b.indices i := by
    by_cases atFront : i=31
    · simpa only [atFront] using fr
    · have hp := hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
      exact (ix i (by omega) atFront (by omega) (by omega) (by omega)).trans (obs.frame.ports i (by
        simp only [referencePort,List.mem_cons,List.not_mem_nil,or_false]; omega))
  obtain ⟨B,E,X,W,V⟩:=read_after_selector obs.frame h.live
  have B' : physicalB p.n out=physicalB p.n f := by unfold physicalB;rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have E' : physicalE p.n out=physicalE p.n f := by unfold physicalE;rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have X' : physicalX p.n out=physicalX p.n f := by unfold physicalX;rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have W' : physicalW p.n out=physicalW p.n f := by unfold physicalW;rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  have V' : physicalValues p.n out=physicalValues p.n f := by unfold physicalValues;rw [mem,ix _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  refine ⟨v,r,f,out,eo,ho,stored_round_views h ports (B'.trans B) (E'.trans E) (X'.trans X) (W'.trans W) (V'.trans V),ctl',obs,?_,?_,X'.trans X,W'.trans W,V'.trans V,cv⟩
  · exact ix _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ix _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem create_priced_checkpoint {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (h : StoredRound p A base j s) (ctl : RoundControls p s) :
    ∃ (u : ℕ) (out : MachineState), execute roundLookahead u {s with pc:=0}=some out ∧
      Halted roundLookahead out ∧ IndividualCheckpoint p A base j out ∧
      u≤3000027*(p.n+1)^2*p.L := by
  obtain ⟨v,r,f,out,eo,ho,next,controls,obs,flag,_,X,W,V,cv⟩:=lookahead_stored_priced h ctl
  have unit : 1≤(p.n+1)^2*p.L:=by
    have first : 1≤(p.n+1)^2:=one_le_pow₀ (by omega)
    exact le_trans first (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left ((p.n+1)^2) p.level_positive)
  exact ⟨v+27,out,eo,ho,⟨next,controls,_,r,f,obs,flag,X,W,V⟩,by nlinarith only [cv,unit]⟩

end NLARootIndividualReference
end
