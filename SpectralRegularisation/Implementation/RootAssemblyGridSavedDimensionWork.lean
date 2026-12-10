module


public import SpectralRegularisation.Implementation.RootAssemblyGridOriginalFrameWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridOrigin
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection NLARootAssemblyChildCrop
  NLARootAssemblyStoredChild
open NLANaturalIndexCode NLARootAssemblyChildReceiver NLAStridedRowCopyProgram NLAStridedRowCopyData NLARootAssemblyStridedFrame
open scoped Matrix.Norms.L2Operator BigOperators

theorem crop_saved (n m : ℕ) (s : MachineState) (hm : m≤n)
    (nn : s.indices 0=n) (dd : s.indices 114013=n-m) (endOK : s.indices 91065+2*(n*n)≤s.indices 31)
    {ticks : ℕ} {final : MachineState} (exec : execute cropProgram ticks {s with pc:=0}=some final) (halt : Halted cropProgram final) :
    final.indices 150082=n := by
  let g:=run assignments {s with pc:=0}
  have ea:=program_correct assignments {s with pc:=0} rfl
  obtain ⟨a,b,c,d,e,f,p,q,k⟩:=args s n m hm nn dd
  obtain ⟨t,o,ex,hlt,cost,cp,frame,idx,reg⟩:=exact_copy (n-m) (n-m) n (n-m)
    (sourceStart n m (s.indices 91065)) (packet n (s.indices 31)+2) {g with pc:=0}
    rfl a b c d e f (by omega) le_rfl (Or.inl (separate _ _ _ _ hm endOK))
  have em:=execute_sequence (program assignments) rowCopyProgram {s with pc:=0} g o _ _ ea.1 ea.2.1 ex
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ em exec (halted_sequence _ _ _ hlt) halt).2
  rw [←eq]
  exact (idx 150082 (by decide)).trans (by simp [g,assignments,run,applyAssignment,destination,value,nn])

theorem move_saved (n m : ℕ) (s : MachineState) (hm : m≤n)
    (nn : s.indices 0=n) (dd : s.indices 114013=n-m)
    (bound : s.indices 91065+2*(n*n)≤s.indices 31)
    {t : ℕ} {o : MachineState} (exec : execute moveProgram t {s with pc:=0}=some o)
    (halt : Halted moveProgram o) : o.indices 150082=n := by
  obtain ⟨u,a,ea,ha,_,ar⟩:=crop n m s hm nn dd bound
  obtain ⟨v,b,eb,hb,_,br⟩:=NLARootAssemblyChildPacket.finish (n-m) (packet n (s.indices 31)) a ar.dimension ar.pointer
  have ex:=execute_sequence cropProgram NLARootAssemblyChildPacket.finishProgram {s with pc:=0} a b u v ea ha eb
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex exec (halted_sequence _ _ _ hb) halt).2
  have keep : b.indices 150082=a.indices 150082:=
    execute_keeps_index _ 150082 _ {a with pc:=0} b (by unfold programKeepsIndex; decide) eb
  rw [←eq];exact keep.trans (crop_saved n m s hm nn dd bound ea ha)

end NLARootAssemblyGridOrigin
end
