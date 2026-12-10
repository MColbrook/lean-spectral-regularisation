module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactCheckpointWork
public import SpectralRegularisation.Implementation.RootIndividualRoundCompiledStretchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator NLABalancedRecoveryStageSequence

def compactedIndividualBody {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram (individualBody sch be) compact

theorem compacted_individual_body_advances {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {s : MachineState}
    (acc : accelerated p) (h : IndividualCheckpoint p A base j s) (one : s.indices 114016=1) :
    ∃ (t c : ℕ) (f : MachineState),execute (compactedIndividualBody sch be) (t+1+c)
        (NLARootIndividualLoop.ready s)=some f ∧ Halted (compactedIndividualBody sch be) f ∧
      IndividualCheckpoint p A base (j+1) (NLARootIndividualLoop.ready f) ∧ Layout p.n f ∧
      c≤12*compactEnd p.n+96 := by
  obtain ⟨t,a,ea,ha,next⟩:=individual_body_advances sch hq be adopt acc h one
  have restored : IndividualCheckpoint p A base (j+1) a := by
    simpa [NLARootIndividualLoop.ready,Function.update_eq_self] using
      checkpoint_registers next a.pc (a.indices 6)
  obtain ⟨c,b,eb,hb,cc,layout,cp,_,_⟩:=compact_individual_checkpoint restored
  have shifted:=checkpoint_registers cp ((individualBody sch be).length+b.pc) (b.indices 6)
  simp only [Function.update_eq_self] at shifted
  have out:=checkpoint_registers shifted 0 1
  exact ⟨t,c,_,execute_sequence _ _ _ _ _ _ _ ea ha eb,halted_sequence _ _ _ hb,out,{layout with},cc⟩

end NLARootIndividualReference
end
