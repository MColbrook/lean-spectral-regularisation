module


public import SpectralRegularisation.Implementation.RootAssemblyGridSavedDimensionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyChildReceiver NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement
  NLARootAssemblyRetainedCollection NLARootAssemblyChildCrop NLARootAssemblyStoredChild
open scoped Matrix.Norms.L2Operator BigOperators Classical

structure Snapshot (n : ℕ) (s o : MachineState) : Prop where
  saved : o.indices 150082=n
  bad : o.indices 114013=s.indices 114013
  nodes : o.indices 120004=s.indices 120004
  scores : o.indices 114011=s.indices 114011
  cutoff : o.registers 114001=s.registers 114001
  tolerance : o.registers 90000=s.registers 90000
  frontier : protectedEnd n s≤o.indices 31
  protectedMemory : ∀ j,j<protectedEnd n s → o.memory j=s.memory j

theorem stopped_snapshot {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hh : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013)
    {ticks : ℕ} {o : MachineState} (exec : execute stoppedProgram ticks {s with pc:=0}=some o)
    (halt : Halted stoppedProgram o) : Snapshot n s o := by
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,mb,powb,cm,_,_,theory⟩:=
    child_on_stop_ready res hn hA hd hh flag bad
  have fits : a.indices 91065+2*(n*n)≤a.indices 31 := by rw [tp,front];omega
  obtain ⟨v,b,eb,hb,cv,br⟩:=move n m a (by omega) dim (count.trans md.symm) fits
  have pre:=dispatch_prefix res flag bad ea ha
  have size:=move_saved n m a (by omega) dim (count.trans md.symm) fits eb hb
  have ex:=execute_sequence dispatched moveProgram {s with pc:=0} a b u v ea ha eb
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ex exec (halted_sequence _ _ _ hb) halt).2
  have ix (j : ℕ) (h : programKeepsIndex stoppedProgram j) : o.indices j=s.indices j :=
    execute_keeps_index _ j _ {s with pc:=0} o h exec
  have re : NLARealRegisterFrames.programRealWritesBelow stoppedProgram 89999 := by
    unfold NLARealRegisterFrames.programRealWritesBelow;decide
  have real (j : ℕ) (h : 89999≤j) : o.registers j=s.registers j :=
    NLARealRegisterFrames.execute_keeps_large_reals stoppedProgram 89999 _ _ o re exec j h
  refine ⟨by rw [←same];exact size,ix 114013 (by unfold programKeepsIndex;decide),ix 120004 (by unfold programKeepsIndex;decide),
    ix 114011 (by unfold programKeepsIndex;decide),real 114001 (by decide),real 90000 (by decide),?_,?_⟩
  · rw [←same]
    change protectedEnd n s≤b.indices 31
    rw [br.frontier];unfold packet;omega
  · intro j hj
    rw [←same];change b.memory j=_
    exact (br.frame j (Or.inl (by unfold packet;omega))).trans (pre.2 j hj)

end NLARootAssemblyGridOrigin
end
