module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblySpectrumWrite
open DeterministicSpectralRegularisation

def appendCode:Program:=[
  .indexBranchLT 42 43 1 14,
  .read 0 40 2,.add 0 0 0 3,.add 0 0 8 4,.write 41 0 5,.indexAdd 40 40 44 6,.indexAdd 41 41 44 7,
  .read 1 40 8,.add 1 1 1 9,.add 1 1 13 10,.write 41 1 11,.indexAdd 40 40 44 12,.indexAdd 41 41 44 13,
  .indexAdd 42 42 44 0,.halt]

def bumped (f:MachineState):MachineState:=
  let a:=f.indices 40
  let b:=f.indices 41
  let x:=f.memory a+f.memory a+f.registers 8
  let y:=f.memory (a+1)+f.memory (a+1)+f.registers 13
  { pc:=0
    indices:=Function.update (Function.update (Function.update f.indices 40 (a+2)) 41 (b+2)) 42 (f.indices 42+1)
    registers:=Function.update (Function.update f.registers 0 x) 1 y
    memory:=Function.update (Function.update f.memory b x) (b+1) y }

theorem step_append (f:MachineState) (pc:f.pc=0) (one:f.indices 44=1) (go:f.indices 42<f.indices 43)
    (diff:f.indices 40+1≠f.indices 41) : execute appendCode 14 f=some (bumped f):=by
  simp [execute,step,appendCode,bumped,pc,one,go,diff]
  all_goals first | rfl | (funext i;simp [Function.update_apply];split_ifs <;> simp_all <;> omega)

structure Acc (s f:MachineState) (i:ℕ):Prop where
  pc:f.pc=0
  src:f.indices 40=s.indices 40+2*i
  dst:f.indices 41=s.indices 41+2*i
  count:f.indices 42=i
  indices:∀ j,j≠40 → j≠41 → j≠42 → f.indices j=s.indices j
  reals:∀ j,2≤j → f.registers j=s.registers j
  cells:∀ j,j< i → ∀ b,b<2 → f.memory (s.indices 41+2*j+b)=2*s.memory (s.indices 40+2*j+b)+(if b=0 then s.registers 8 else s.registers 13)
  frame:∀ j,j<s.indices 41 ∨ s.indices 41+2*i≤j → f.memory j=s.memory j

theorem next_append {s f:MachineState} {i:ℕ} (h:Acc s f i) (space:s.indices 40+2*s.indices 43≤s.indices 41)
    (lt:i<s.indices 43): Acc s (bumped f) (i+1):=by
  let a:=s.indices 40+2*i
  let b:=s.indices 41+2*i
  have ra:f.indices 40=a:=h.src
  have rb:f.indices 41=b:=h.dst
  have realA:f.memory a=s.memory a:=h.frame _ (Or.inl (by dsimp [a];omega))
  have imagA:f.memory (a+1)=s.memory (a+1):=h.frame _ (Or.inl (by dsimp [a];omega))
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [bumped,h.src];omega
  · simp [bumped,h.dst];omega
  · simp [bumped,h.count]
  · intro j l r c;simpa [bumped,l,r,c] using h.indices j l r c
  · intro j hj
    have h0:j≠0:=by omega
    have h1:j≠1:=by omega
    simpa [bumped,h0,h1] using h.reals j hj
  · intro j hj k hk
    by_cases same:j=i
    · subst j
      rcases (by omega : k=0 ∨ k=1) with rfl|rfl
      · change (bumped f).memory (b+0)=2*s.memory (a+0)+s.registers 8
        simp [bumped,ra,rb,realA,h.reals 8 (by decide),two_mul]
      · change (bumped f).memory (b+1)=2*s.memory (a+1)+s.registers 13
        simp [bumped,ra,rb,imagA,h.reals 13 (by decide),two_mul]
    · have h0:s.indices 41+2*j+k≠b:=by dsimp [b];omega
      have h1:s.indices 41+2*j+k≠b+1:=by dsimp [b];omega
      simp only [bumped,rb,Function.update_of_ne h1,Function.update_of_ne h0]
      exact h.cells j (by omega) k hk
  · intro j region
    have h0:j≠b:=by dsimp [b];omega
    have h1:j≠b+1:=by dsimp [b];omega
    simp only [bumped,rb,Function.update_of_ne h1,Function.update_of_ne h0]
    exact h.frame j (by omega)

end NLARootAssemblySpectrumWrite
end
