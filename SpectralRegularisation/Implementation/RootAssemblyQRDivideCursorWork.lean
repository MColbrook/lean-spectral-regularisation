module

public import SpectralRegularisation.Implementation.RootAssemblyQRDivideMemoryWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDivideAppendMachineWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

structure DivideCursor (s:MachineState) (k:ℕ) (g:MachineState):Prop where
  pc:g.pc=7
  one:g.indices 99=1
  input:g.indices 96=s.indices 105+k
  output:g.indices 97=s.indices 31+k
  qbase:g.indices 107=s.indices 31
  diag:g.indices 108=s.indices 31+2*s.indices 106
  memory:g.memory=dividedPrefix s.memory (s.indices 105) (s.indices 31) k (s.registers 14)
  indices:∀ (i:ℕ), (i < 95 ∨ (99 < i ∧ i≠107 ∧ i≠108)) → g.indices i=s.indices i
  registers:∀ (i:ℕ), i≠11 → g.registers i=s.registers i

theorem divide_cursor_zero (s:MachineState):DivideCursor s 0 (divideStart s):=by
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [divideStart]
  · simp [divideStart]
  · simp [divideStart]
  · simp [divideStart]
  · simp [divideStart,two_mul]
  · exact (divided_prefix_zero _ _ _ _).symm
  · intro i hi
    simp [divideStart,Function.update_of_ne (by omega:i≠95),Function.update_of_ne (by omega:i≠96),
      Function.update_of_ne (by omega:i≠97),Function.update_of_ne (by omega:i≠98),Function.update_of_ne (by omega:i≠99),
      Function.update_of_ne (by omega:i≠107),Function.update_of_ne (by omega:i≠108)]
  · exact fun _ _=>rfl

theorem divide_cursor_next {s g:MachineState} {k:ℕ} (h:DivideCursor s k g)
    (source:s.indices 105+2*s.indices 106≤s.indices 31) (klt:k<2*s.indices 106):
    DivideCursor s (k+1) (divideNext g):=by
  have original:g.memory (g.indices 96)=s.memory (s.indices 105+k):=by
    rw [h.input,h.memory,divided_prefix_out _ _ _ _ _ _ (Or.inl (by omega))]
  have den:=h.registers 14 (by decide)
  refine ⟨rfl,by simpa [divideNext] using h.one,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [divideNext,h.input,Nat.add_assoc]
  · simp [divideNext,h.output,Nat.add_assoc]
  · simpa [divideNext] using h.qbase
  · simpa [divideNext] using h.diag
  · change Function.update g.memory (g.indices 97) (g.memory (g.indices 96)/g.registers 14)=_
    rw [original,den,h.memory,h.output,divided_prefix_succ]
  · intro i hi
    simpa [divideNext,Function.update_of_ne (by omega:i≠96),Function.update_of_ne (by omega:i≠97)] using h.indices i hi
  · intro i hi
    simpa [divideNext,Function.update_of_ne hi] using h.registers i hi

theorem divide_prefix_execution (s:MachineState) (source:s.indices 105+2*s.indices 106≤s.indices 31)
    (positive:s.registers 14≠0) (k:ℕ) (bound:k≤2*s.indices 106):
    ∃ g:MachineState,execute divideAppend (6*k) (divideStart s)=some g ∧ DivideCursor s k g:=by
  induction k with
  | zero => exact ⟨_,rfl,divide_cursor_zero s⟩
  | succ k ih =>
    obtain ⟨g,run,c⟩:=ih (by omega)
    have order:g.indices 97<g.indices 108:=by rw [c.output,c.diag];omega
    have trans:=divide_one g c.pc c.one (by rwa [c.registers 14 (by decide)]) order
    refine ⟨_,?_,divide_cursor_next c source (by omega)⟩
    rw [show 6*(k+1)=6*k+6 by omega,execute_add,run]
    exact trans
end NLARootMixedQR
end
