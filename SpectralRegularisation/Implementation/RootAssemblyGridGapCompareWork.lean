module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation

def comparePair : Program :=
  [.mul 5 3 3 1,.mul 6 4 4 2,.add 5 5 6 3,.literal 6 0 4,
   .branchEQ 5 6 12 5,.branchLT 5 0 6 12,.copy 0 5 7,.branchLT 3 6 8 9,
   .sub 3 6 3 9,.branchLT 4 6 10 11,.sub 4 6 4 11,.add 1 3 4 12,.halt]

def sq (s : MachineState) := s.registers 3*s.registers 3+s.registers 4*s.registers 4
def sumAbs (s : MachineState) := |s.registers 3|+|s.registers 4|
def improve (s : MachineState) := sq s≠0 ∧ sq s<s.registers 0
open scoped Classical

structure Selected (s f : MachineState) : Prop where
  best : f.registers 0=if improve s then sq s else s.registers 0
  lone : f.registers 1=if improve s then sumAbs s else s.registers 1
  frame : ∀ j,7≤j → f.registers j=s.registers j
  mem : f.memory=s.memory
  idx : f.indices=s.indices

theorem compare_run (s : MachineState) :
    ∃ t f,execute comparePair t {s with pc:=0}=some f ∧ Halted comparePair f ∧ t≤12 ∧ Selected s f := by
  let v:=Function.update (Function.update s.registers 5 (sq s)) 6 0
  let g:={s with pc:=4,registers:=v}
  have first : execute comparePair 4 {s with pc:=0}=some g := by
    simp [execute,step,comparePair,g,v,sq]
    funext j;simp [Function.update_apply];split_ifs <;> simp_all
  have keep (j : ℕ) (hj : 7≤j) : v j=s.registers j:=by simp [v,show j≠5 by omega,show j≠6 by omega]
  by_cases zero : sq s=0
  · let f:={g with pc:=12}
    have ex : execute comparePair 1 g=some f:=by simp [execute,step,comparePair,g,f,v,zero]
    exact ⟨4+1,f,by rw [execute_add,first,Option.bind_some,ex],rfl,by decide,by simp [f,g,v,improve,zero],
      by simp [f,g,v,improve,zero],keep,rfl,rfl⟩
  by_cases lt : sq s<s.registers 0
  · let f:={g with pc:=12,registers:=Function.update (Function.update (Function.update (Function.update
      v 0 (sq s)) 3 |s.registers 3|) 4 |s.registers 4|) 1 (sumAbs s)}
    have control : ∃ t,execute comparePair t g=some f ∧ t≤8:=by
      by_cases x : s.registers 3<0 <;> by_cases y : s.registers 4<0
      · refine ⟨8,?_,by decide⟩
        simp [execute,step,comparePair,f,g,v,zero,lt,x,y,sumAbs,abs_of_neg x,abs_of_neg y]
      · refine ⟨7,?_,by decide⟩
        simp [execute,step,comparePair,f,g,v,zero,lt,x,y,sumAbs,abs_of_neg x,abs_of_nonneg (le_of_not_gt y)]
        funext j;simp [Function.update_apply];split_ifs <;> simp_all
      · refine ⟨7,?_,by decide⟩
        simp [execute,step,comparePair,f,g,v,zero,lt,x,y,sumAbs,abs_of_nonneg (le_of_not_gt x),abs_of_neg y]
        funext j;simp [Function.update_apply];split_ifs <;> simp_all
      · refine ⟨6,?_,by decide⟩
        simp [execute,step,comparePair,f,g,v,zero,lt,x,y,sumAbs,abs_of_nonneg (le_of_not_gt x),abs_of_nonneg (le_of_not_gt y)]
        funext j;simp [Function.update_apply];split_ifs <;> simp_all
    obtain ⟨t,ex,ct⟩:=control
    refine ⟨4+t,f,by rw [execute_add,first,Option.bind_some,ex],rfl,by omega,?_,?_,?_,rfl,rfl⟩
    · simp [f,g,v,improve,zero,lt]
    · simp [f,g,v,improve,zero,lt]
    · intro j hj;simp [f,g,show j≠0 by omega,show j≠1 by omega,show j≠3 by omega,show j≠4 by omega,keep j hj]
  · let f:={g with pc:=12}
    have ex : execute comparePair 2 g=some f:=by simp [execute,step,comparePair,g,f,v,zero,lt]
    exact ⟨4+2,f,by rw [execute_add,first,Option.bind_some,ex],rfl,by decide,by simp [f,g,v,improve,lt],
      by simp [f,g,v,improve,lt],keep,rfl,rfl⟩

end NLARootAssemblyGridRadius
end
