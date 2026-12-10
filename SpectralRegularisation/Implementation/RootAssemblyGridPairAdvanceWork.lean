module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridBuild
open DeterministicSpectralRegularisation

def advance : Program :=
  [.indexLiteral 51 1 1,.indexAdd 48 48 51 2,.indexAdd 50 50 51 3,
   .indexBranchLT 50 45 6 4,.indexLiteral 50 0 5,.indexAdd 49 49 51 6,.halt]

theorem advance_run (s : MachineState) (lastCol : s.indices 50<s.indices 45)
    (linear : s.indices 49*s.indices 45+s.indices 50=s.indices 48) :
    ∃ t f,execute advance t {s with pc:=0}=some f ∧ Halted advance f ∧ t≤6 ∧
      f.indices 48=s.indices 48+1 ∧ f.indices 50<s.indices 45 ∧
      f.indices 49*s.indices 45+f.indices 50=s.indices 48+1 ∧
      (∀ j,j<48 ∨ 52≤j → f.indices j=s.indices j) ∧ f.memory=s.memory ∧ f.registers=s.registers := by
  let v:=Function.update (Function.update (Function.update s.indices 51 1) 48 (s.indices 48+1)) 50 (s.indices 50+1)
  by_cases lt : s.indices 50+1<s.indices 45
  · let f:={s with pc:=6,indices:=v}
    refine ⟨4,f,?_,rfl,by decide,?_,?_,?_,?_,rfl,rfl⟩
    · simp [f,v,execute,step,advance,lt]
    · simp [f,v]
    · simpa [f,v] using lt
    · simp [f,v];omega
    · intro j hj;simp [f,v,Function.update_apply,show j≠48 by omega,show j≠50 by omega,show j≠51 by omega]
  · let f:={s with pc:=6,indices:=Function.update (Function.update v 50 0) 49 (s.indices 49+1)}
    refine ⟨6,f,?_,rfl,by decide,?_,?_,?_,?_,rfl,rfl⟩
    · simp [f,v,execute,step,advance,lt]
    · simp [f,v]
    · simp [f,v];omega
    · simp [f,v,Nat.succ_mul];omega
    · intro j hj;simp [f,v,Function.update_apply,show j≠48 by omega,show j≠49 by omega,show j≠50 by omega,show j≠51 by omega]

end NLARootAssemblyGridBuild
end
