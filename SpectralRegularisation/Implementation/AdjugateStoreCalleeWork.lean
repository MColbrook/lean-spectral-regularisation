module

public import SpectralRegularisation.Implementation.AdjugateArgumentFramesWork
public import SpectralRegularisation.Implementation.AdjugateScalarStagesWork

@[expose] public section

noncomputable section
namespace NLAAdjugateStoreCallee
open DeterministicSpectralRegularisation NLAAdjugateProgram NLAAdjugateCache
open NLAAdjugateMinorAlgebra NLAAdjugateScalarStages

theorem store_stage (k source output : ℕ) (s : MachineState)
 (hp : s.pc=address 9) (h : StaticCache k source output s) (hZero : s.registers 34=0) :
 ∃ final,execute adjugateProgram 9 s=some final ∧ final.pc=address 4 ∧
 StaticCache k source output final ∧
 readComplex final.memory (s.indices 54013) 0=writtenValue s ∧
 (∀ x,x<s.indices 54013 ∨ s.indices 54013+2 ≤ x → final.memory x=s.memory x) ∧
 final.indices 54005=s.indices 54005+1 ∧ final.indices 54013=s.indices 54013+2 ∧
 final.registers 33= -s.registers 33 ∧
 (∀ i,i≠54005 → i≠54013 → final.indices i=s.indices i) ∧
 (∀ i,i≠8 → i≠9 → i≠33 → final.registers i=s.registers i) := by
 let initial : MachineState:={s with pc:=0}
 let u:=storedState initial
 obtain ⟨he,hh⟩:=store_execute initial rfl h.one hZero
 have hex:=execute_call 9 4 storeProgram (by decide) rfl s u hp 8 he hh
 let final:=callResult 9 4 u
 refine ⟨final,hex,rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
 · constructor <;> simp [final,u,callResult,relocateState,storedState,initial,
    h.order,h.sourceBase,h.outputBase,h.minorOrder,h.square,h.outputWords,
    h.minorPointer,h.minorSquare,h.minorWords,h.determinantPointer,h.endPointer,h.zero,h.one,h.two]
 · exact stored_value initial
 · exact stored_frame initial
 · simp [final,u,callResult,relocateState,storedState,initial]
 · simp [final,u,callResult,relocateState,storedState,initial]
 · simp [final,u,callResult,relocateState,storedState,initial]
 · intro i hI hJ
   simp [final,u,callResult,relocateState,storedState,initial,hI,hJ]
 · intro i hI hJ hK
   simp [final,u,callResult,relocateState,storedState,initial,hI,hJ,hK]

end NLAAdjugateStoreCallee
end
