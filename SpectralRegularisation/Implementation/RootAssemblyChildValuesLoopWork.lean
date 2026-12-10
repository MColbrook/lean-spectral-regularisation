module


public import SpectralRegularisation.Implementation.RootAssemblyChildValuesStepWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation

theorem append_values (s:MachineState) (zero:s.indices 42=0) (one:s.indices 44=1) (space:s.indices 40+2*s.indices 43≤s.indices 41):
    ∃ f,execute appendCode (14*s.indices 43+1) {s with pc:=0}=some f ∧ Halted appendCode f ∧
      (∀ j,j<s.indices 43 → ∀ b,b<2 → f.memory (s.indices 41+2*j+b)=2*s.memory (s.indices 40+2*j+b)+(if b=0 then s.registers 8 else s.registers 13)) ∧
      (∀ j,j<s.indices 41 ∨ s.indices 41+2*s.indices 43≤j → f.memory j=s.memory j) ∧
      (∀ j,43≤j → f.indices j=s.indices j) ∧ (∀ j,2≤j → f.registers j=s.registers j) := by
  let g:={s with pc:=0}
  have start:Acc s g 0:=by
    refine ⟨rfl,by simp [g],by simp [g],zero,fun _ _ _ _=>rfl,fun _ _=>rfl,?_,fun _ _=>rfl⟩
    intro j h;omega
  have loop (k:ℕ) (hk:k≤s.indices 43):∃ f,execute appendCode (14*k) {s with pc:=0}=some f ∧ Acc s f k:=by
    induction k with
    | zero=>exact ⟨g,rfl,start⟩
    | succ k ih=>
      obtain ⟨f,ex,ok⟩:=ih (by omega)
      have get (j:ℕ) (hj:43≤j):f.indices j=s.indices j:=ok.indices j (by omega) (by omega) (by omega)
      have step':=step_append f ok.pc ((get _ (by decide)).trans one) (by rw [ok.count,get _ (by decide)];omega)
        (by rw [ok.src,ok.dst];omega)
      refine ⟨bumped f,?_,next_append ok space (by omega)⟩
      rw [show 14*(k+1)=14*k+14 by omega,execute_add,ex,Option.bind_some];exact step'
  obtain ⟨f,ex,h⟩:=loop _ le_rfl
  have no:¬f.indices 42<f.indices 43:=by rw [h.count,h.indices 43 (by decide) (by decide) (by decide)];omega
  refine ⟨{f with pc:=14},?_,rfl,h.cells,h.frame,fun j hj=>h.indices j (by omega) (by omega) (by omega),h.reals⟩
  rw [execute_add,ex,Option.bind_some]
  simp [execute,step,appendCode,h.pc,no]

end NLARootAssemblySpectrumWrite
end
