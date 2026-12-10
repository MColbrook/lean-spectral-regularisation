module

public import SpectralRegularisation.Implementation.RootIndividualRoundLookaheadCodeWork
public import SpectralRegularisation.Implementation.RootIndividualRoundDecisionCongruenceWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential
  NLARootReferenceContinuation NLARootRecurrentSelector NLABalancedRecoveryStageSequence NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator

theorem stored_round_views {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {a s : MachineState}
    (h : StoredRound p A base j a)
    (ix : ∀ i, i ∈ [0,31,120001,120002,120003,120004,118000] → s.indices i=a.indices i)
    (B : physicalB p.n s=physicalB p.n a) (E : physicalE p.n s=physicalE p.n a)
    (X : physicalX p.n s=physicalX p.n a) (W : physicalW p.n s=physicalW p.n a)
    (V : physicalValues p.n s=physicalValues p.n a) : StoredRound p A base j s := by
  obtain ⟨trial,proxy,m⟩:=h.materialized
  refine ⟨h.seed,by rw [B,E]; exact h.ledger,⟨trial,proxy,?_⟩,?_,?_⟩
  · refine ⟨(ix 0 (by decide)).trans m.dimension,?_,E.trans m.error,?_,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [ix 120001 (by decide),ix 31 (by decide)]; exact m.frontier
    · rw [W,X]; exact m.left_inverse
    · rw [X,W]; exact m.right_inverse
    · rw [B,X,V,W]; exact m.diagonalization
    · rw [V]; exact m.injective
    · rw [B]; exact m.simple
    · rw [B]; exact m.rank
    · rw [B]; exact m.small
    · rw [B]; exact m.retention
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals rw [ix _ (by decide),ix 31 (by decide)]
    exacts [h.live.current,h.live.right,h.live.inverse,h.live.nodes,h.live.proxy]
  · exact ⟨fun i=>X ▸ h.normalized.columns i,W ▸ h.normalized.inverse⟩

/-- A look-ahead scan puts its dispatch in low index registers, rewinds the
scratch frontier, and yields a valid input for the selected branch. -/
theorem lookahead_stored {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (v : ℕ) (r raw out : MachineState), execute roundLookahead (v+27) {b with pc:=0}=some out ∧
      Halted roundLookahead out ∧ StoredRound p A base j out ∧ RoundControls p out ∧
      RoundObservation p A base j b r raw ∧ out.indices 114016=raw.indices 114016 ∧
      out.indices 114013=raw.indices 114013 ∧ physicalX p.n out=physicalX p.n b ∧
      physicalW p.n out=physicalW p.n b ∧ physicalValues p.n out=physicalValues p.n b := by
  obtain ⟨v,r,f,ev,hv,_,obs⟩:=scan_stored_round h ctl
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
  refine ⟨v,r,f,out,eo,ho,stored_round_views h ports (B'.trans B) (E'.trans E) (X'.trans X) (W'.trans W) (V'.trans V),ctl',obs,?_,?_,X'.trans X,W'.trans W,V'.trans V⟩
  · exact ix _ (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact ix _ (by decide) (by decide) (by decide) (by decide) (by decide)

end NLARootIndividualReference
end
