module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation

def radiusSave : Program :=
  [.indexToReal 2 0 1,.mul 2 2 1 2,.add 2 2 2 3,.div 2 2 90 4,
   .literal 3 1 5,.branchLT 2 3 6 7,.copy 2 3 7,.write 99 2 8,.halt]

def quotient (s : MachineState) := ((s.indices 0:ℝ)*s.registers 1+(s.indices 0:ℝ)*s.registers 1)/s.registers 90
def radiusValue (s : MachineState) := max 1 (2*(s.indices 0:ℝ)*s.registers 1/s.registers 90)

theorem radius_save (s : MachineState) (nonzero : s.registers 90≠0) :
    ∃ t f,execute radiusSave t {s with pc:=0}=some f ∧ Halted radiusSave f ∧ t≤8 ∧
      f.memory=Function.update s.memory (s.indices 99) (radiusValue s) ∧ f.indices=s.indices ∧
      (∀ j,4≤j → f.registers j=s.registers j) := by
  let q:=quotient s
  have eq : radiusValue s=max 1 q :=by unfold radiusValue q quotient;ring_nf
  let f:={s with pc:=8,registers:=Function.update (Function.update s.registers 2 (max 1 q)) 3 1,memory:=Function.update s.memory (s.indices 99) (max 1 q)}
  have frame (j : ℕ) (hj : 4≤j) : f.registers j=s.registers j:=by
    simp [f,show j≠2 by omega,show j≠3 by omega]
  by_cases lt : q<1
  · have branch : ((s.indices 0:ℝ)*s.registers 1+(s.indices 0:ℝ)*s.registers 1)/s.registers 90<1:=lt
    refine ⟨8,f,?_,rfl,by decide,by simp [f,eq],rfl,frame⟩
    simp [execute,step,radiusSave,nonzero,f,max_eq_left lt.le,branch]
    funext j;simp [Function.update_apply];split_ifs <;> simp_all
  · have branch : ¬((s.indices 0:ℝ)*s.registers 1+(s.indices 0:ℝ)*s.registers 1)/s.registers 90<1:=lt
    refine ⟨7,f,?_,rfl,by decide,by simp [f,eq],rfl,frame⟩
    simp [execute,step,radiusSave,nonzero,f,max_eq_right (le_of_not_gt branch),branch,q,quotient]
  
end NLARootAssemblyGridRadius
end
