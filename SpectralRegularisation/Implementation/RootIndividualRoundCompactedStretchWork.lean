module

public import SpectralRegularisation.Implementation.RootIndividualRoundCompactedBodyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootTerminalContinuation
  NLARootTerminalCompact NLARootReferenceContinuation NLARootRecurrentSelector
  NLAExternalUniformMatrixBackend NLARootGeneralGenerator NLABalancedRecoveryStageSequence

theorem compact_layout_registers {n : ℕ} {s : MachineState} (h : Layout n s) (pc v : ℕ) :
    Layout n {s with pc:=pc,indices:=Function.update s.indices 6 v} :=
  ⟨h.dimension,h.proxy,h.right,h.inverse,h.nodes,h.current,h.front⟩

def prepareCompactedIndividual : Program := sequenceProgram roundLookahead compact
def compactedIndividualStretch {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (be : UniformBackend) :=
  sequenceProgram prepareCompactedIndividual (NLARootIndividualLoop.program (compactedIndividualBody sch be))

/-- A fixed program repeatedly corrects, scans and compacts the reference.
Every loop checkpoint has the same allocation frontier, independent of how
many earlier individual updates were executed. -/
theorem compacted_individual_stretch {q R : ℕ} (sch : NLAFixedRankMatrix.Scheme q R) (hq : 2≤q)
    (be : UniformBackend) {C : ℝ} (adopt : FastRetainedAdoption sch C)
    {p : Parameters} {A base : CMatrix p.n} {j : ℕ} {b : MachineState}
    (acc : accelerated p) (h : StoredRound p A base j b) (ctl : RoundControls p b) :
    ∃ (ticks k : ℕ) (f : MachineState),
      execute (compactedIndividualStretch sch be) ticks {b with pc:=0}=some f ∧
      Halted (compactedIndividualStretch sch be) f ∧ k<T p ∧
      IndividualCheckpoint p A base k f ∧ Layout p.n f ∧ f.indices 114016≠1 := by
  obtain ⟨u,a,ea,ha,ca⟩:=create_individual_checkpoint h ctl
  obtain ⟨c,s,es,hs,cc,layout,cp,_,_⟩:=compact_individual_checkpoint ca
  have init:=execute_sequence _ _ _ _ _ _ _ ea ha es
  have ih:=halted_sequence roundLookahead compact s hs
  let first:=relocateState roundLookahead.length s
  have startCP : IndividualCheckpoint p A base j {first with pc:=0}:=by
    simpa only [Function.update_eq_self,first,relocateState] using checkpoint_registers cp 0 (s.indices 6)
  have startLayout : Layout p.n {first with pc:=0}:={layout with}
  let I (k : ℕ) (s : MachineState):=IndividualCheckpoint p A base k s ∧ Layout p.n s
  let P:=compactedIndividualBody sch be
  let Done (s : MachineState):=∃ k : ℕ,k<T p ∧ I k s ∧ s.indices 114016≠1
  have cap (k : ℕ) (s : MachineState) (inv : I k s) : k<T p:=
    terminal_ledger_length inv.1.stored.seed inv.1.stored.ledger
  have stop (k : ℕ) (s : MachineState) (inv : I k s) (flag : s.indices 114016≠1) :
      Done (NLARootIndividualLoop.exitState P s) := by
    refine ⟨k,cap k s inv,⟨checkpoint_registers inv.1 (4+P.length) 1,
      compact_layout_registers inv.2 (4+P.length) 1⟩,?_⟩
    simpa [NLARootIndividualLoop.exitState,NLARootIndividualLoop.ready] using flag
  have advance (k : ℕ) (s : MachineState) (inv : I k s) (one : s.indices 114016=1) :
      ∃ (t : ℕ) (f : MachineState),execute P t (NLARootIndividualLoop.ready s)=some f ∧
        Halted P f ∧ I (k+1) (NLARootIndividualLoop.ready f) := by
    obtain ⟨t,c,f,ex,hx,cp,lay,_⟩:=compacted_individual_body_advances sch hq be adopt acc inv.1 one
    exact ⟨_,f,ex,hx,cp,compact_layout_registers lay 0 1⟩
  have initial : I j {first with pc:=0}:=⟨startCP,startLayout⟩
  have small:=cap j _ initial
  obtain ⟨t,f,ex,hx,k,less,inv,flag⟩:=NLARootIndividualLoop.finite_execution P (T p) I Done cap stop advance
    (T p-j) j {first with pc:=0} (by omega) rfl initial
  have next:=checkpoint_registers inv.1 (prepareCompactedIndividual.length+f.pc) (f.indices 6)
  simp only [Function.update_eq_self] at next
  exact ⟨u+1+c+1+t,k,_,execute_sequence _ _ _ _ _ _ _ init ih ex,halted_sequence _ _ _ hx,
    less,next,{inv.2 with},flag⟩

end NLARootIndividualReference
end
