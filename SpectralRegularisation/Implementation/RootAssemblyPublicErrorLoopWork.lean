module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPublicError
open DeterministicSpectralRegularisation

/-- Subtract input words two locations ahead of the destination from the
strided stored parent matrix, writing the perturbation at addresses starting at zero. -/
def errorLoop:Program:=[
  .indexBranchLT 203 204 1 8,.read 0 201 2,.read 1 202 3,.sub 0 0 1 4,.write 203 0 5,
  .indexAdd 201 201 205 6,.indexAdd 202 202 206 7,.indexAdd 203 203 206 0,.halt]

def bumped (f:MachineState):MachineState:=
  let x:=f.memory (f.indices 201)-f.memory (f.indices 202)
  { pc:=0
    indices:=Function.update (Function.update (Function.update f.indices 201 (f.indices 201+4)) 202 (f.indices 202+1)) 203 (f.indices 203+1)
    registers:=Function.update (Function.update f.registers 1 (f.memory (f.indices 202))) 0 x
    memory:=Function.update f.memory (f.indices 203) x }

theorem step_error (f:MachineState) (pc:f.pc=0) (one:f.indices 206=1) (four:f.indices 205=4) (active:f.indices 203<f.indices 204):
    execute errorLoop 8 f=some (bumped f):=by
  simp [execute,step,errorLoop,pc,one,four,active,bumped]
  funext i;simp [Function.update_apply];split_ifs <;> simp_all

structure ErrorInv (s f:MachineState) (i:ℕ):Prop where
  pc:f.pc=0
  atM:f.indices 201=s.indices 201+4*i
  atA:f.indices 202=2+i
  counter:f.indices 203=i
  indices:∀ j,j≠201 → j≠202 → j≠203 → f.indices j=s.indices j
  reals:∀ j,2≤j → f.registers j=s.registers j
  doneWords:∀ j,j< i → f.memory j=s.memory (s.indices 201+4*j)-s.memory (2+j)
  future:∀ j,i≤j → f.memory j=s.memory j

theorem inv_next {s f:MachineState} {i:ℕ} (h:ErrorInv s f i) (space:s.indices 204≤s.indices 201)
    (lt:i<s.indices 204): ErrorInv s (bumped f) (i+1):=by
  have fm:f.memory (f.indices 201)=s.memory (s.indices 201+4*i):=by
    rw [h.atM];apply h.future;omega
  have fa:f.memory (f.indices 202)=s.memory (2+i):=by
    rw [h.atA];apply h.future;omega
  refine ⟨rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · simp [bumped,h.atM];omega
  · simp [bumped,h.atA];omega
  · simp [bumped,h.counter]
  · intro j a b c
    simpa [bumped,a,b,c] using h.indices j a b c
  · intro j hj
    have a:j≠0:=by omega
    have b:j≠1:=by omega
    simpa [bumped,a,b] using h.reals j hj
  · intro j hj
    by_cases same:j=i
    · subst j;simp [bumped,h.counter,fm,fa]
    · simpa [bumped,h.counter,same] using h.doneWords j (by omega)
  · intro j hj
    have diff:j≠i:=by omega
    simpa [bumped,h.counter,diff] using h.future j (by omega)

theorem write_error_words (s:MachineState) (zero:s.indices 203=0) (a:s.indices 202=2)
    (one:s.indices 206=1) (four:s.indices 205=4) (space:s.indices 204≤s.indices 201) :
    ∃ f,execute errorLoop (8*s.indices 204+1) {s with pc:=0}=some f ∧ Halted errorLoop f ∧
      (∀ j,j<s.indices 204 → f.memory j=s.memory (s.indices 201+4*j)-s.memory (2+j)) ∧
      (∀ j,s.indices 204≤j → f.memory j=s.memory j) ∧ (∀ j,204≤j → f.indices j=s.indices j) := by
  let g:={s with pc:=0}
  have start:ErrorInv s g 0:=by
    refine ⟨rfl,by simp [g],by simpa [g] using a,zero,fun _ _ _ _=>rfl,fun _ _=>rfl,?_,fun _ _=>rfl⟩
    intro j h;omega
  have loop (k:ℕ) (hk:k≤s.indices 204):∃ f,execute errorLoop (8*k) {s with pc:=0}=some f ∧ ErrorInv s f k:=by
    induction k with
    | zero=>exact ⟨g,rfl,start⟩
    | succ k ih=>
      obtain ⟨f,ex,ok⟩:=ih (by omega)
      have get (j:ℕ) (hj:204≤j):f.indices j=s.indices j:=ok.indices j (by omega) (by omega) (by omega)
      have step':=step_error f ok.pc ((get _ (by decide)).trans one) ((get _ (by decide)).trans four)
        (by rw [ok.counter,get _ (by decide)];omega)
      refine ⟨bumped f,?_,inv_next ok space (by omega)⟩
      rw [show 8*(k+1)=8*k+8 by omega,execute_add,ex,Option.bind_some];exact step'
  obtain ⟨f,ex,h⟩:=loop _ le_rfl
  have no:¬f.indices 203<f.indices 204:=by rw [h.counter,h.indices 204 (by decide) (by decide) (by decide)];omega
  refine ⟨{f with pc:=8},?_,rfl,h.doneWords,h.future,fun j hj=>h.indices j (by omega) (by omega) (by omega)⟩
  rw [execute_add,ex,Option.bind_some]
  simp [execute,step,errorLoop,h.pc,no]

end NLARootAssemblyPublicError
end
