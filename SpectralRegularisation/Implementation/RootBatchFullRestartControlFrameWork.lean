module

public import SpectralRegularisation.Implementation.RootBatchExecutedGeneralCorrectionWork
public import SpectralRegularisation.Implementation.RootIndividualRoundControlsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Log.Correction
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootIndividualReference NLARootReferenceContinuation NLARootTerminalContinuation
open scoped Matrix.Norms.L2Operator
theorem RestartData.transport {p:Parameters}{B E:CMatrix p.n}{r:ℕ}{a f:MachineState}(h:RestartData (p:=p) B E r a)
    (mem:f.memory=a.memory)(keep:∀i,i∈[0,31,120001,120002,120003,120004,118000]→f.indices i=a.indices i):
    RestartData (p:=p) B E r f:=by
  have eb:physicalB p.n f=physicalB p.n a:=by unfold physicalB;rw [mem,keep _ (by decide)]
  have ee:physicalE p.n f=physicalE p.n a:=by unfold physicalE;rw [mem,keep _ (by decide)]
  have ex:physicalX p.n f=physicalX p.n a:=by unfold physicalX;rw [mem,keep _ (by decide)]
  have ew:physicalW p.n f=physicalW p.n a:=by unfold physicalW;rw [mem,keep _ (by decide)]
  have ev:physicalValues p.n f=physicalValues p.n a:=by unfold physicalValues;rw [mem,keep _ (by decide)]
  have m:=h.installed
  have sp:=h.spans
  refine ⟨?_,?_,?_,ee.trans h.error,?_,?_,?_⟩
  · constructor
    · exact (keep _ (by decide)).trans m.dimension
    · rw [keep _ (by decide),keep _ (by decide)];exact m.frontier
    · rfl
    · rw [ex,ew];exact m.left_inverse
    · rw [ex,ew];exact m.right_inverse
    · rw [eb,ex,ev,ew];exact m.diagonalization
    · rw [ev];exact m.injective
    · rw [eb];exact m.simple
    · simp
    · simpa only [sub_self,frob_zero] using (eta_positive p).le
    · linarith only [norm_nonneg (physicalB p.n f).charpoly.discr]
  · constructor
    · rw [keep _ (by decide),keep _ (by decide)];exact sp.current
    · rw [keep _ (by decide),keep _ (by decide)];exact sp.right
    · rw [keep _ (by decide),keep _ (by decide)];exact sp.inverse
    · rw [keep _ (by decide),keep _ (by decide)];exact sp.nodes
    · rw [keep _ (by decide),keep _ (by decide)];exact sp.proxy
  · constructor
    · rw [ex];exact h.norms.columns
    · rw [ew];exact h.norms.inverse
  · rw [eb];exact h.correctionRank
  · rw [eb];exact h.small
  · rw [eb];exact h.retention
theorem keep_controls_after_correction {p:Parameters}{B E:CMatrix p.n}{r:ℕ}{a f:MachineState}{t:ℕ}{code:Program}
    (controls:RoundControls p a)(ex:execute code t {a with pc:=0}=some f)(halt:Halted code f)(h:RestartData (p:=p) B E r f):
    ∃ out,execute (keepRoundControls code) (t+22) {a with pc:=0}=some out ∧ Halted (keepRoundControls code) out ∧
      RoundControls p out ∧ RestartData (p:=p) B E r out:=by
  obtain ⟨out,go,stop,c,mem,ports⟩:=keep_round_controls code a f t controls ex halt
  exact ⟨out,go,stop,c,h.transport mem ports⟩
end NLARootBatch.Log.Correction
end
