module

public import SpectralRegularisation.Implementation.AdjugateStageWork

@[expose] public section

noncomputable section
namespace NLAAdjugateSelectionCache
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateCache NLAAdjugateLayout

theorem selected_ready (row col : ℕ) (s : MachineState)
 (h2 : s.indices 2=row) (h3 : s.indices 3=col) (hZero : s.indices 54098=0) :
 let t:=run selectedAssignments s
 t.indices 54020=row ∧ t.indices 54021=col ∧ t.indices 54022=1 := by
 simp [selectedAssignments,run,applyAssignment,destination,value,h2,h3,hZero]

theorem empty_ready (s : MachineState) :
 let t:=run emptyAssignments s
 t.indices 54020=0 ∧ t.indices 54021=0 ∧ t.indices 54022=0 := by
 simp [emptyAssignments,run,applyAssignment,destination,value]

theorem return_ready (k source output row col flag : ℕ) (s : MachineState)
 (h : StaticCache k source output s)
 (hrow : s.indices 54020=row) (hcol : s.indices 54021=col) (hflag : s.indices 54022=flag) :
 let t:=run returnAssignments s
 t.indices 0=k ∧ t.indices 1=row ∧ t.indices 2=col ∧ t.indices 3=flag ∧
 t.indices 15=output ∧ t.indices 16=minorBase k output ∧ t.indices 17=workspaceEnd k output := by
 simp [returnAssignments,run,applyAssignment,destination,value,h.order,h.outputBase,
  h.minorPointer,h.endPointer,h.zero,hrow,hcol,hflag]

theorem selection_static (k source output : ℕ) (xs : List Assignment)
 (hx : xs∈[emptyAssignments,selectedAssignments,returnAssignments]) (s : MachineState)
 (h : StaticCache k source output s) : StaticCache k source output (run xs s) := by
 constructor <;>
  (simp only [List.mem_cons,List.not_mem_nil,or_false] at hx;rcases hx with rfl|rfl|rfl) <;>
  simp [emptyAssignments,selectedAssignments,returnAssignments,run,applyAssignment,destination,value,
    h.order,h.sourceBase,h.outputBase,h.minorOrder,h.square,h.outputWords,h.minorPointer,
    h.minorSquare,h.minorWords,h.determinantPointer,h.endPointer,h.zero,h.one,h.two]

end NLAAdjugateSelectionCache
end
