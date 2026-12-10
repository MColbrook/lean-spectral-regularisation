module


public import SpectralRegularisation.Implementation.RootAssemblyChildReceiverWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyChildReceiver
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal NLABalancedRecoveryStageSequence
  NLAMatrixMemoryRefinement NLARootAssemblyRetainedCollection NLARootAssemblyChildCrop
  NLARootAssemblyStoredChild
open scoped Matrix.Norms.L2Operator BigOperators

theorem dimension_after_move (n m : ℕ) (s : MachineState) (hm : m≤n)
    (nn : s.indices 0=n) (dd : s.indices 114013=n-m)
    (bound : s.indices 91065+2*(n*n)≤s.indices 31)
    {t : ℕ} {o : MachineState} (exec : execute moveProgram t {s with pc:=0}=some o)
    (halt : Halted moveProgram o) : o.indices 150083=n-m := by
  obtain ⟨u,a,ea,ha,_,ar⟩:=crop n m s hm nn dd bound
  obtain ⟨v,b,eb,hb,_,br⟩:=NLARootAssemblyChildPacket.finish (n-m) (packet n (s.indices 31)) a ar.dimension ar.pointer
  have ex:=execute_sequence cropProgram NLARootAssemblyChildPacket.finishProgram {s with pc:=0} a b u v ea ha eb
  have eq:=(execute_halted_trace_unique _ _ _ _ _ _ ex exec (halted_sequence _ _ _ hb) halt).2
  have keep : b.indices 150083=a.indices 150083:=
    execute_keeps_index _ 150083 _ {a with pc:=0} b (by unfold programKeepsIndex; decide) eb
  rw [←eq];exact keep.trans ar.dimension

end NLARootAssemblyChildReceiver
end
