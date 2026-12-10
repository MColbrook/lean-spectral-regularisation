module

public import SpectralRegularisation.Implementation.RootAssemblyMixedReferenceGuardWork
public import SpectralRegularisation.Implementation.RootAssemblyFrozenInstalledPacketWork
public import SpectralRegularisation.Implementation.RootIndividualRoundStoredWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MixedReference
open Matrix DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARootLocalStagePotential NLARootReferenceContinuation
  NLARootRecurrentSelector NLARootIndividualReference
open scoped Matrix.Norms.L2Operator

/-- All data needed for the frozen branch, stored before a subsequent publication route. -/
structure FrozenPayload (p:Parameters) (A:CMatrix p.n) (s:MachineState) : Prop where
  words: ∃ scores:Fin p.n→ℝ, ∃ flags:Finset (Fin p.n),FrozenInstalled p A scores flags s ∧
    (∀ i,0≤scores i) ∧ (∀ i,i∈flags ↔ 4*M p<scores i) ∧ flags.card≤paperM p.n p.depth
  tolerance:s.registers 90000=p.delta
  spans:StoredSpans p.n s.indices

def markFrozen : Program := [.indexLiteral 114016 3 1,.halt]
def markedFrozen (s:MachineState) : MachineState:={s with pc:=1,indices:=Function.update s.indices 114016 3}

theorem mark_frozen (s:MachineState) (pc:s.pc=0) :
    execute markFrozen 1 s=some (markedFrozen s) ∧ Halted markFrozen (markedFrozen s) ∧
      (markedFrozen s).indices 114016=3 := by
  simp [markFrozen,markedFrozen,execute,step,Halted,pc]

theorem FrozenPayload.mark {p:Parameters} {A:CMatrix p.n} {s:MachineState} (h:FrozenPayload p A s):
    FrozenPayload p A (markedFrozen s):=by
  obtain ⟨scores,flags,ins,pos,iff,count⟩:=h.words
  exact ⟨⟨scores,flags,⟨ins.dimension,ins.span,ins.close,ins.inverse,ins.diagonalization,ins.injective,ins.threshold,ins.scores,ins.count,ins.cap⟩,
    pos,iff,count⟩,h.tolerance,⟨h.spans.current,h.spans.right,h.spans.inverse,h.spans.nodes,h.spans.proxy⟩⟩

theorem FrozenPayload.scratch {p:Parameters} {A:CMatrix p.n} {s:MachineState} (h:FrozenPayload p A s) (off pc:ℕ):
    FrozenPayload p A (frame (relocateState off s) pc):=by
  obtain ⟨scores,flags,ins,pos,iff,count⟩:=h.words
  exact ⟨⟨scores,flags,⟨ins.dimension,ins.span,ins.close,ins.inverse,ins.diagonalization,ins.injective,ins.threshold,ins.scores,ins.count,ins.cap⟩,
    pos,iff,count⟩,h.tolerance,⟨h.spans.current,h.spans.right,h.spans.inverse,h.spans.nodes,h.spans.proxy⟩⟩
end NLARootBatch.MixedReference
end
