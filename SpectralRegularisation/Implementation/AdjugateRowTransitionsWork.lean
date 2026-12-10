module

public import SpectralRegularisation.Implementation.AdjugateStateInvariantWork
public import SpectralRegularisation.Implementation.AdjugateScalarStagesWork

@[expose] public section

noncomputable section
namespace NLAAdjugateRowTransitions
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateCache
open NLAAdjugateScalarStages NLAAdjugateStateInvariant NLAAdjugateAlgebra

theorem rowStart_stage (k source output row : ℕ) (initial s : MachineState)
 (hp : s.pc=address 3) (h : OuterInvariant k source output initial row s) :
 ∃ final,execute adjugateProgram 3 s=some final ∧ final.pc=address 4 ∧
 InnerInvariant k source output initial row 0 final := by
 let a : MachineState:={s with pc:=0}
 let u:=rowStarted a
 obtain ⟨he,hh⟩:=rowStart_execute a rfl
 have hex:=execute_call 3 4 rowStartProgram (by decide) rfl s u hp 2 he hh
 let final:=callResult 3 4 u
 refine ⟨final,hex,rfl,?_⟩
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · constructor <;> simp [final,u,callResult,relocateState,rowStarted,a,
    h.static.order,h.static.sourceBase,h.static.outputBase,h.static.minorOrder,h.static.square,h.static.outputWords,
    h.static.minorPointer,h.static.minorSquare,h.static.minorWords,h.static.determinantPointer,
    h.static.endPointer,h.static.zero,h.static.one,h.static.two]
 · simpa [final,u,callResult,relocateState,rowStarted,a] using h.rowCounter
 · simp [final,u,callResult,relocateState,rowStarted,a]
 · simpa [final,u,callResult,relocateState,rowStarted,a] using h.cursor
 · simpa [final,u,callResult,relocateState,rowStarted,a] using h.rowSign
 · simpa [final,u,callResult,relocateState,rowStarted,a] using h.rowSign
 · simpa [final,u,callResult,relocateState,rowStarted,a] using h.zero
 · intro i j hij
   exact h.completed i j (by omega)
 · exact h.memoryFrame
 · intro i hi
   simpa [final,u,callResult,relocateState,rowStarted,a,show i≠54005 by omega] using h.indexFrame i hi
 · intro i hi
   simpa [final,u,callResult,relocateState,rowStarted,a,show i≠33 by omega] using h.realFrame i hi

theorem rowAdvance_stage (k source output row : ℕ) (initial s : MachineState)
 (hp : s.pc=address 10) (h : InnerInvariant k source output initial row k s) :
 ∃ final,execute adjugateProgram 3 s=some final ∧ final.pc=address 2 ∧
 OuterInvariant k source output initial (row+1) final := by
 let a : MachineState:={s with pc:=0}
 let u:=rowAdvanced a
 obtain ⟨he,hh⟩:=rowAdvance_execute a rfl h.static.one h.zero
 have hex:=execute_call 10 2 rowAdvanceProgram (by decide) rfl s u hp 2 he hh
 let final:=callResult 10 2 u
 refine ⟨final,hex,rfl,?_⟩
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · constructor <;> simp [final,u,callResult,relocateState,rowAdvanced,a,
    h.static.order,h.static.sourceBase,h.static.outputBase,h.static.minorOrder,h.static.square,h.static.outputWords,
    h.static.minorPointer,h.static.minorSquare,h.static.minorWords,h.static.determinantPointer,
    h.static.endPointer,h.static.zero,h.static.one,h.static.two]
 · simp [final,u,callResult,relocateState,rowAdvanced,a,h.rowCounter]
 · simpa [final,u,callResult,relocateState,rowAdvanced,a,Nat.add_mul] using h.cursor
 · simpa [final,u,callResult,relocateState,rowAdvanced,a,h.rowSign] using row_sign_next row
 · simpa [final,u,callResult,relocateState,rowAdvanced,a] using h.zero
 · intro i j hi
   exact h.completed i j (by omega)
 · exact h.memoryFrame
 · intro i hi
   simpa [final,u,callResult,relocateState,rowAdvanced,a,show i≠54004 by omega] using h.indexFrame i hi
 · intro i hi
   simpa [final,u,callResult,relocateState,rowAdvanced,a,show i≠32 by omega] using h.realFrame i hi

end NLAAdjugateRowTransitions
end
