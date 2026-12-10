module

public import SpectralRegularisation.Implementation.AdjugateArgumentFramesWork

@[expose] public section

noncomputable section
namespace NLAAdjugateMinorCallee
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAAdjugateProgram
open NLAAdjugateCache NLAAdjugateStage NLAAdjugateArgumentFrames NLAAdjugateLayout
open NLAAdjugateMinorAlgebra

theorem minor_stage (k source output row col : ℕ) (s : MachineState)
 (hp : s.pc=address 5) (h : StaticCache k source output s)
 (hrow : s.indices 54004=row) (hcol : s.indices 54005=col)
 (hk : 0<k) (hr : row<k) (hc : col<k) (hSep : source+2*k*k ≤ output) :
 ∃ ticks final,execute adjugateProgram ticks s=some final ∧ final.pc=address 7 ∧
 ticks ≤ 100*(k+1)^2+7 ∧ StaticCache k source output final ∧
 matrixWords final.memory (minorBase k output) (k-1)=
  minorWords s.memory source (k-1) col row ∧
 (∀ x,x<minorBase k output ∨ determinantBase k output ≤ x → final.memory x=s.memory x) ∧
 (∀ i,54000 ≤ i → final.indices i=s.indices i) ∧
 (∀ i,32 ≤ i → final.registers i=s.registers i) := by
 let a:=assignmentResult 5 6 minorAssignments s
 have hArg : execute adjugateProgram 6 s=some a := by
  simpa [a,minorAssignments] using assignments_execute 5 6 minorAssignments (by decide) rfl s hp
 have hReady : a.indices 0=k ∧ a.indices 1=col ∧ a.indices 2=row ∧
  a.indices 15=source ∧ a.indices 16=minorBase k output := by
  simpa [a,assignmentResult,callResult,relocateState] using minor_ready k source output row col
   {s with pc:=0} (static_pc k source output 0 s h) hrow hcol
 let initial : MachineState:={a with pc:=0}
 obtain ⟨ticks,u,he,hh,ht,hCount,hOut,hEnd,hWords,hMemory,hIndices,hReals⟩:=
  NLAAdjugateMinorExecution.minorProgram_correct k source (minorBase k output) col row initial
   hk hc hr (source_before_minor k source output hSep) rfl
   hReady.1 hReady.2.1 hReady.2.2.1 hReady.2.2.2.1 hReady.2.2.2.2
 have heCall:=execute_call 6 7 minorProgram (by decide) rfl a u rfl ticks he hh
 let final:=callResult 6 7 u
 have hiFinal : ∀ i,54000 ≤ i → final.indices i=s.indices i := by
  intro i hi
  exact (hIndices i (by omega)).trans (result_indices 5 6 minorAssignments (by simp) s i hi)
 have hrFinal : ∀ i,32 ≤ i → final.registers i=s.registers i := by
  intro i hi
  exact (hReals i hi).trans (congrFun (assignment_reals 5 6 minorAssignments s) i)
 have hmA : initial.memory=s.memory := assignment_memory 5 6 minorAssignments s
 have hex : execute adjugateProgram (6+(ticks+1)) s=some final := by
  rw [execute_add,hArg,Option.bind_some]
  exact heCall
 refine ⟨6+(ticks+1),final,hex,rfl,by omega,
  static_transfer k source output s final h hiFinal,?_,?_,hiFinal,hrFinal⟩
 · simpa only [final,callResult,relocateState,hmA] using hWords
 · intro x hx
   have hx' : x<minorBase k output ∨ minorBase k output+2*((k-1)*(k-1)) ≤ x := by
    simpa only [determinantBase] using hx
   exact (hMemory x hx').trans (congrFun hmA x)

end NLAAdjugateMinorCallee
end
