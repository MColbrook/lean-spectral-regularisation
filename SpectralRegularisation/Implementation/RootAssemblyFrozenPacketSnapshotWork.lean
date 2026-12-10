module

public import SpectralRegularisation.Implementation.RootAssemblyFrozenRecursivePacketWork
public import SpectralRegularisation.Implementation.RootAssemblyCurrentCoreFrameWork
public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalSnapshotWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1400000
namespace NLARootIndividualReference
open Matrix DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootRecurrentSelector
  NLARootLiteralFirstSelection NLARootAssemblyFirstStop NLARootAssemblyPhysicalChild
  NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection
  NLARootAssemblyChildCrop NLARootAssemblyStoredChild NLARootAssemblyChildReceiver NLARootAssemblyGridOrigin
open NLARootReferenceContinuation
open scoped Matrix.Norms.L2Operator BigOperators Classical

/-- The packed recursive input leaves the authentic corrected spectrum, both
basis pointers and every word of the selector's protected prefix available. -/
theorem frozen_packet_snapshot {p:Parameters} {A:CMatrix p.n} {ticks:ℕ} {s o:MachineState} {scores:Fin p.n→ℝ} {flags:Finset (Fin p.n)}
    (I:FrozenInstalled p A scores flags s) (normA:‖A‖≤1) (acc:accelerated p)
    (nonneg:∀ i,0≤scores i) (marked:∀ i,i∈flags ↔ 4*M p<scores i) (positive:0<flags.card) (bound:flags.card≤paperM p.n p.depth)
    (exec:execute roundPacket ticks {s with pc:=0}=some o) (halt:Halted roundPacket o):
    Snapshot p.n s o ∧ o.indices 120002=s.indices 120002 ∧ o.indices 120003=s.indices 120003:=by
  obtain ⟨less,_,_⟩:=current_child_size acc bound
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,cm,mono,selected,theory⟩:=
    child_from_frozen_batch s scores flags (NLASpectralBounds.nearestGap (nodes p.n s))
      I.dimension I.span normA p.delta_half I.close I.inverse I.diagonalization nonneg marked I.threshold I.scores I.count positive less I.cap
  have fits : a.indices 91065+2*(p.n*p.n)≤a.indices 31 := by rw [tp,front];omega
  obtain ⟨v,b,eb,hb,cv,br⟩:=move p.n m a (by omega) dim (count.trans (I.count.trans md.symm)) fits
  have pre:=current_core_prefix I.dimension I.span I.inverse ea ha
  have size:=move_saved p.n m a (by omega) dim (count.trans (I.count.trans md.symm)) fits eb hb
  have ex:=execute_sequence core moveProgram {s with pc:=0} a b u v ea ha eb
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ex exec (halted_sequence _ _ _ hb) halt).2
  have ix (z:ℕ) (f:programKeepsIndex roundPacket z):o.indices z=s.indices z:=
    execute_keeps_index _ z _ {s with pc:=0} o f exec
  have re:NLARealRegisterFrames.programRealWritesBelow roundPacket 89999:=by
    unfold NLARealRegisterFrames.programRealWritesBelow;decide
  have real (i:ℕ) (hi : 89999 ≤ i):o.registers i=s.registers i:=
    NLARealRegisterFrames.execute_keeps_large_reals roundPacket 89999 _ _ o re exec i hi
  refine ⟨⟨by rw [←same];exact size,ix 114013 (by unfold programKeepsIndex;decide),
    ix 120004 (by unfold programKeepsIndex;decide),ix 114011 (by unfold programKeepsIndex;decide),
    real 114001 (by decide),real 90000 (by decide),?_,?_⟩,
    ix 120002 (by unfold programKeepsIndex;decide),ix 120003 (by unfold programKeepsIndex;decide)⟩
  · rw [←same]
    change protectedEnd p.n s≤b.indices 31
    rw [br.frontier];unfold packet;omega
  · intro z hz
    rw [←same];change b.memory z=_
    exact (br.frame z (Or.inl (by unfold packet;omega))).trans (pre.2 z hz)
end NLARootIndividualReference
end
