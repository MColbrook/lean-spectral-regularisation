module

public import SpectralRegularisation.Implementation.AdjugateVectorScalarWork

@[expose] public section

noncomputable section
namespace NLAAdjugateVectorReturn
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateVectorProgram NLAAdjugateVectorCache NLAAdjugateVectorStage NLAAdjugateVectorScalar NLAAdjugateVectorLayout

theorem return_execute (k output row col flag : ℕ) (s : MachineState)
 (hp : s.pc=address 8) (hc : Cached k output row col flag s) :
 ∃ t,execute vectorProgram 11 s=some t ∧ Halted vectorProgram t ∧
 t.indices 0=k ∧ t.indices 1=row ∧ t.indices 2=col ∧ t.indices 3=flag ∧
 t.indices 15=output ∧ t.indices 16=rightBase k output ∧
 t.indices 17=leftBase k output ∧ t.indices 18=vectorEnd k output ∧
 t.registers 0=s.registers 40 ∧ t.memory=s.memory ∧
 (∀ i,55100 ≤ i → t.indices i=s.indices i) ∧
 (∀ i,41 ≤ i → t.registers i=s.registers i) := by
 let a:=assignmentResult 8 9 returnAssignments s
 have hA:=assignments_execute 8 9 returnAssignments (by decide) rfl s hp
 change execute vectorProgram 9 s=some a at hA
 have hV : a.indices 0=k ∧ a.indices 1=row ∧ a.indices 2=col ∧ a.indices 3=flag ∧
  a.indices 15=output ∧ a.indices 16=rightBase k output ∧
  a.indices 17=leftBase k output ∧ a.indices 18=vectorEnd k output :=
  return_ready k output row col flag {s with pc:=0} (cached_pc k output row col flag 0 s hc)
 obtain ⟨t,he,hh,hm,hi,h0,hr⟩:=restore_execute a rfl
 have hAR : a.registers=s.registers:=assignment_reals 8 9 returnAssignments s
 refine ⟨t,?_,hh,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · rw [show 11=9+2 by decide,execute_add,hA,Option.bind_some]
   exact he
 · exact (congrFun hi 0).trans hV.1
 · exact (congrFun hi 1).trans hV.2.1
 · exact (congrFun hi 2).trans hV.2.2.1
 · exact (congrFun hi 3).trans hV.2.2.2.1
 · exact (congrFun hi 15).trans hV.2.2.2.2.1
 · exact (congrFun hi 16).trans hV.2.2.2.2.2.1
 · exact (congrFun hi 17).trans hV.2.2.2.2.2.2.1
 · exact (congrFun hi 18).trans hV.2.2.2.2.2.2.2
 · exact h0.trans (congrFun hAR 40)
 · funext x
   exact (congrFun hm x).trans (congrFun (assignment_memory 8 9 returnAssignments s) x)
 · intro i hi'
   exact (congrFun hi i).trans (assignment_high 8 9 returnAssignments (by simp) s i hi')
 · intro i hi'
   exact (hr i (by omega)).trans (congrFun hAR i)

end NLAAdjugateVectorReturn
end
