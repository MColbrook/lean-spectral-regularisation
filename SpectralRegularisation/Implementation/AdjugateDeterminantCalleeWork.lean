module

public import SpectralRegularisation.Implementation.AdjugateArgumentFramesWork
public import SpectralRegularisation.Implementation.AdjugateAlgebraWork

@[expose] public section

noncomputable section
namespace NLAAdjugateDeterminantCallee
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram
open NLAAdjugateCache NLAAdjugateStage NLAAdjugateArgumentFrames NLAAdjugateLayout
open NLAAdjugateMinorAlgebra NLAAdjugateAlgebra

theorem determinant_stage (k source output : ℕ) (s : MachineState)
 (hp : s.pc=address 7) (h : StaticCache k source output s) (hk : 0<k) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 9 ∧
 ticks ≤ 200*k^3+5 ∧ StaticCache k source output final ∧
 (⟨final.registers 8,final.registers 9⟩:ℂ)=
  (matrixWords s.memory (minorBase k output) (k-1)).det ∧
 (∀ x,x<determinantBase k output ∨ workspaceEnd k output ≤ x → final.memory x=s.memory x) ∧
 (∀ i,54000 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → final.registers i=s.registers i) := by
 let a:=assignmentResult 7 8 determinantAssignments s
 have hArg : execute adjugateProgram 4 s=some a := by
  simpa [a,determinantAssignments] using assignments_execute 7 8 determinantAssignments (by decide) rfl s hp
 have hReady : a.indices 0=k-1 ∧ a.indices 15=minorBase k output ∧
  a.indices 17=determinantBase k output := by
  simpa [a,assignmentResult,callResult,relocateState] using
   determinant_ready k source output {s with pc:=0} (static_pc k source output 0 s h)
 let initial : MachineState:={a with pc:=0}
 obtain ⟨ticks,u,he,ht,hDiv,hu⟩:=NLAExactPivotDeterminantDraft.determinantProgram_correct
  (k-1) (minorBase k output) (determinantBase k output) initial rfl
  hReady.1 hReady.2.1 hReady.2.2 (by simp [determinantBase,Nat.mul_assoc])
 have heCall:=execute_call 8 9 determinantProgram (by decide) rfl a u rfl ticks he hu.halted
 let final:=callResult 8 9 u
 have hiFinal : ∀ i,54000 ≤ i → final.indices i=s.indices i := by
  intro i hi
  exact (hu.indices i (by omega)).trans (result_indices 7 8 determinantAssignments (by simp) s i hi)
 have hrFinal : ∀ i,32 ≤ i → final.registers i=s.registers i := by
  intro i hi
  exact (hu.reals i hi).trans (congrFun (assignment_reals 7 8 determinantAssignments s) i)
 have hmA : initial.memory=s.memory := assignment_memory 7 8 determinantAssignments s
 have hex : execute adjugateProgram (4+(ticks+1)) s=some final := by
  rw [execute_add,hArg,Option.bind_some]
  exact heCall
 have hClock : NLAExactPivotDeterminantDraft.clock (k-1)=200*k^3 := by
  unfold NLAExactPivotDeterminantDraft.clock
  rw [show k-1+1=k by omega]
 refine ⟨4+(ticks+1),final,hex,rfl,by omega,
  static_transfer k source output s final h hiFinal,?_,?_,hiFinal,hrFinal⟩
 · simpa only [final,callResult,relocateState,determinantSource_eq,hmA] using hu.value
 · intro x hx
   have hx' : x<determinantBase k output ∨ determinantBase k output+2*(k-1)*(k-1) ≤ x := by
    simpa only [workspaceEnd,Nat.mul_assoc] using hx
   exact (hu.memory x hx').trans (congrFun hmA x)

end NLAAdjugateDeterminantCallee
end
