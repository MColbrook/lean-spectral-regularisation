module

public import SpectralRegularisation.Implementation.RootIndividualRoundPricedLookaheadWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedGainWork
public import SpectralRegularisation.Implementation.RootIndividualCompactedBodyUniformClockWork
public import SpectralRegularisation.Implementation.RootAssemblyBatchMaterializedRestartWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace NLARootBatch.PricedIteration
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootIndividualReference
  NLARootTerminalCompact NLARootLocalStagePotential NLARootTerminalContinuation NLARootReferenceContinuation NLARootRecurrentSelector
open scoped Matrix.Norms.L2Operator

def restartCompact := sequenceProgram roundLookahead compact

theorem priced_restart_compact {p:Parameters} {A base:CMatrix p.n} {j:ℕ} {s:MachineState}
    (h:StoredRound p A base j s) (ctl:RoundControls p s):
    ∃ t f,execute restartCompact t {s with pc:=0}=some f ∧ Halted restartCompact f ∧
      IndividualCheckpoint p A base j f ∧ Layout p.n f ∧ stateEnergy p f=stateEnergy p s ∧
      t≤3000400*(p.n+1)^2*p.L := by
  obtain ⟨v,a,go,hh,check,ct⟩:=create_priced_checkpoint h ctl
  have same:=lookahead_preserves_energy h ctl go hh
  obtain ⟨c,f,run,halt,time,lay,cp,_,energy⟩:=compact_individual_checkpoint check
  have next:=checkpoint_registers cp (roundLookahead.length+f.pc) (f.indices 6)
  simp only [Function.update_eq_self] at next
  refine ⟨_,_,execute_sequence _ _ _ _ _ _ _ go hh run,halted_sequence _ _ _ halt,next,
    ⟨lay.dimension,lay.proxy,lay.right,lay.inverse,lay.nodes,lay.current,lay.front⟩,energy.trans same,?_⟩
  have cCap:c≤300*(p.n+1)^2:=by
    dsimp only [compactEnd,squareWords,vectorWords] at time
    nlinarith only [time,Nat.zero_le p.n]
  have l:1≤p.L:=p.level_positive
  have pr:=Nat.le_mul_of_pos_right (300*(p.n+1)^2) l
  have sc:1≤(p.n+1)^2*p.L:=by
    apply Nat.one_le_iff_ne_zero.mpr
    positivity
  nlinarith only [ct,cCap,pr,sc]
end NLARootBatch.PricedIteration
end
