module

public import SpectralRegularisation.Implementation.RootAssemblyQRDivideCursorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

/-- The new q column starts at the old frontier, has 2n words, and is
followed by the real and imaginary words of its positive R diagonal. -/
theorem divided_column_words (s:MachineState) (start:s.pc=0)
    (source:s.indices 105+2*s.indices 106≤s.indices 31) (den:s.registers 14≠0):
    ∃ f:MachineState,execute divideAppend (12*s.indices 106+13) s=some f ∧ Halted divideAppend f ∧
      f.indices 107=s.indices 31 ∧ f.indices 108=s.indices 31+2*s.indices 106 ∧
      f.indices 31=s.indices 31+2*s.indices 106+2 ∧ f.registers 14=s.registers 14 ∧
      (∀ i:ℕ,i<2*s.indices 106 → f.memory (s.indices 31+i)=s.memory (s.indices 105+i)/s.registers 14) ∧
      f.memory (s.indices 31+2*s.indices 106)=s.registers 14 ∧ f.memory (s.indices 31+2*s.indices 106+1)=0 ∧
      (∀ a:ℕ,a<s.indices 31 ∨ f.indices 31≤a → f.memory a=s.memory a) ∧
      (∀ i:ℕ,i≠31 → (i < 95 ∨ (99 < i ∧ i≠107 ∧ i≠108)) → f.indices i=s.indices i) ∧
      (∀ i:ℕ,i≠11 → f.registers i=s.registers i):=by
  obtain ⟨g,loop,c⟩:=divide_prefix_execution s source den (2*s.indices 106) le_rfl
  have done:g.indices 97=g.indices 108:=c.output.trans c.diag.symm
  obtain ⟨finish,halt⟩:=divide_finish g c.pc c.one done
  have reg:=c.registers 14 (by decide)
  have frontier:(divideFinish g).indices 31=s.indices 31+2*s.indices 106+2:=by simp [divideFinish,c.diag]
  refine ⟨_,?_,halt,by simpa [divideFinish] using c.qbase,by simpa [divideFinish] using c.diag,frontier,
    by simpa [divideFinish] using reg,?_,?_,?_,?_,?_,?_⟩
  · rw [show 12*s.indices 106+13=7+(6*(2*s.indices 106)+6) by omega,execute_add,divide_initialize s start]
    change execute divideAppend (6*(2*s.indices 106)+6) (divideStart s)=_
    rw [execute_add,loop]
    exact finish
  · intro i lt
    simp [divideFinish,c.diag,Function.update_of_ne (by omega:s.indices 31+i≠s.indices 31+2*s.indices 106+1),
      Function.update_of_ne (by omega:s.indices 31+i≠s.indices 31+2*s.indices 106),c.memory,divided_prefix_in _ _ _ _ _ _ lt]
  · simp [divideFinish,c.diag,reg]
  · simp [divideFinish,c.diag]
  · intro a ha
    rw [frontier] at ha
    simp [divideFinish,c.diag,Function.update_of_ne (by omega:a≠s.indices 31+2*s.indices 106+1),
      Function.update_of_ne (by omega:a≠s.indices 31+2*s.indices 106),c.memory,
      divided_prefix_out _ _ _ _ _ _ (by omega : a<s.indices 31 ∨ s.indices 31+2*s.indices 106≤a)]
  · intro i fi hi
    simpa [divideFinish,Function.update_of_ne fi,Function.update_of_ne (by omega:i≠97)] using c.indices i hi
  · intro i hi
    simpa [divideFinish,Function.update_of_ne hi] using c.registers i hi
end NLARootMixedQR
end
