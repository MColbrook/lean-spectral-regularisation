module

public import SpectralRegularisation.Implementation.AdjugateSelectionCacheWork

@[expose] public section

noncomputable section
namespace NLAAdjugateReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram NLAAdjugateCache
open NLAAdjugateStage NLAAdjugateSelectionCache NLAAdjugateLayout

theorem return_execute (k source output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 18) (h : StaticCache k source output s)
 (hrow : s.indices 54020=row) (hcol : s.indices 54021=col) (hflag : s.indices 54022=flag) :
 ∃ final,execute adjugateProgram 8 s=some final ∧ Halted adjugateProgram final ∧
 final.indices 0=k ∧ final.indices 1=row ∧ final.indices 2=col ∧ final.indices 3=flag ∧
 final.indices 15=output ∧ final.indices 16=minorBase k output ∧ final.indices 17=workspaceEnd k output ∧
 final.memory=s.memory ∧ final.registers=s.registers ∧
 (∀ i,54100 ≤ i → final.indices i=s.indices i) := by
 let final:=assignmentResult 18 19 returnAssignments s
 have hex : execute adjugateProgram 8 s=some final := by
  simpa [final,returnAssignments] using assignments_execute 18 19 returnAssignments (by decide) rfl s hp
 have hReady : final.indices 0=k ∧ final.indices 1=row ∧ final.indices 2=col ∧ final.indices 3=flag ∧
  final.indices 15=output ∧ final.indices 16=minorBase k output ∧ final.indices 17=workspaceEnd k output := by
  simpa [final,assignmentResult,callResult,relocateState] using
   NLAAdjugateSelectionCache.return_ready k source output row col flag {s with pc:=0}
    (static_pc k source output 0 s h) hrow hcol hflag
 refine ⟨final,hex,program_halted final rfl,hReady.1,hReady.2.1,hReady.2.2.1,hReady.2.2.2.1,
  hReady.2.2.2.2.1,hReady.2.2.2.2.2.1,hReady.2.2.2.2.2.2,?_,?_,?_⟩
 · funext x
   exact congrFun (assignment_memory 18 19 returnAssignments s) x
 · funext i
   exact congrFun (assignment_reals 18 19 returnAssignments s) i
 · intro i hi
   exact assignment_high 18 19 returnAssignments (by simp) s i hi

end NLAAdjugateReturn
end
