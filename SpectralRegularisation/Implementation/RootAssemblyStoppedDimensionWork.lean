module


public import SpectralRegularisation.Implementation.RootAssemblyChildDimensionWordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyChildReceiver
open DeterministicSpectralRegularisation Matrix NLARootLiteralFirstSelection NLARootLocalStagePotential
  NLARootAssemblyPhysicalChild NLARootAssemblyFirstNonterminal NLABalancedRecoveryStageSequence NLAMatrixMemoryRefinement
  NLARootAssemblyRetainedCollection NLARootAssemblyChildCrop NLARootAssemblyStoredChild
open scoped Matrix.Norms.L2Operator BigOperators Classical

/-- Binds the saved child dimension to the same successful stopped run
whose receiver contains the child packet. -/
theorem stored_dimension {n : ℕ} {A : CMatrix n} {δ : ℝ} {seed : Program} {p : Parameters} {s : MachineState}
    (res : NLARootLiteralFirstSelection.Result n A δ seed p s) (hn : 2≤n) (hA : ‖A‖≤1)
    (hd : 0<δ) (hh : δ<1/2) (flag : s.indices 120190=0) (bad : 0<s.indices 114013)
    {t : ℕ} {o : MachineState} (exec : execute stoppedProgram t {s with pc:=0}=some o)
    (halt : Halted stoppedProgram o) : o.indices 150083=s.indices 114013 := by
  obtain ⟨u,a,m,e,ea,ha,cu,dim,count,tol,sp,jp,tp,front,md,pos,small,mb,powb,cm,_,_,theory⟩:=
    child_on_stop_ready res hn hA hd hh flag bad
  have fits : a.indices 91065+2*(n*n)≤a.indices 31 := by rw [tp,front];omega
  obtain ⟨v,b,eb,hb,cv,br⟩:=move n m a (by omega) dim (count.trans md.symm) fits
  have ex:=execute_sequence dispatched moveProgram {s with pc:=0} a b u v ea ha eb
  have same:=(execute_halted_trace_unique _ _ _ _ _ _ ex exec (halted_sequence _ _ _ hb) halt).2
  rw [←same]
  exact (dimension_after_move n m a (by omega) dim (count.trans md.symm) fits eb hb).trans md

end NLARootAssemblyChildReceiver
end
