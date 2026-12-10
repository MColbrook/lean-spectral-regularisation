module


public import SpectralRegularisation.Implementation.RootAssemblyGridRecordWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridCompact
open DeterministicSpectralRegularisation

def gatherOne : Program :=
  [.read 0 105 1,.indexAdd 105 105 108 2,.read 1 104 3,.indexAdd 104 104 107 4,
   .read 2 104 5,.indexAdd 104 104 107 6,.indexAdd 102 102 107 7,.branchLT 10 0 13 8,
   .write 106 1 9,.indexAdd 106 106 107 10,.write 106 2 11,.indexAdd 106 106 107 12,
   .indexAdd 109 109 107 13,.halt]

def pick (s : MachineState) := s.memory (s.indices 105)≤s.registers 10
open scoped Classical

structure Next (s f : MachineState) : Prop where
  ctr : f.indices 102=s.indices 102+1
  old : f.indices 104=s.indices 104+2
  scores : f.indices 105=s.indices 105+2
  dest : f.indices 106=s.indices 106+(if pick s then 2 else 0)
  count : f.indices 109=s.indices 109+(if pick s then 1 else 0)
  ix : ∀ j,j≠102 → j≠104 → j≠105 → j≠106 → j≠109 → f.indices j=s.indices j
  real : ∀ j,3≤j → f.registers j=s.registers j
  mem : f.memory=if pick s then Function.update
    (Function.update s.memory (s.indices 106) (s.memory (s.indices 104)))
      (s.indices 106+1) (s.memory (s.indices 104+1)) else s.memory

theorem gather_one (s : MachineState) (one : s.indices 107=1) (two : s.indices 108=2) :
    ∃ t f,execute gatherOne t {s with pc:=0}=some f ∧ Halted gatherOne f ∧ t≤13 ∧ Next s f := by
  let ix:=Function.update (Function.update (Function.update s.indices 105 (s.indices 105+2)) 104 (s.indices 104+2)) 102 (s.indices 102+1)
  let r:=Function.update (Function.update (Function.update s.registers 0 (s.memory (s.indices 105))) 1 (s.memory (s.indices 104))) 2 (s.memory (s.indices 104+1))
  let g:={s with pc:=7,indices:=ix,registers:=r}
  have first : execute gatherOne 7 {s with pc:=0}=some g := by simp [execute,step,gatherOne,g,ix,r,one,two]
  have frame (j : ℕ) (hj : 3≤j) : r j=s.registers j:=by simp [r,show j≠0 by omega,show j≠1 by omega,show j≠2 by omega]
  by_cases cut : s.registers 10<s.memory (s.indices 105)
  · let f:={g with pc:=13}
    have ex : execute gatherOne 1 g=some f:=by simp [execute,step,gatherOne,g,r,ix,f,cut]
    refine ⟨7+1,f,by rw [execute_add,first,Option.bind_some,ex],rfl,by decide,?_,?_,?_,?_,?_,?_,frame,?_⟩
    all_goals first | (intros;solve | simp_all [f,g,ix,pick,not_le.mpr cut])
  · let mem:=Function.update (Function.update s.memory (s.indices 106) (s.memory (s.indices 104))) (s.indices 106+1) (s.memory (s.indices 104+1))
    let i':=Function.update (Function.update ix 106 (s.indices 106+2)) 109 (s.indices 109+1)
    let f:={g with pc:=13,indices:=i',memory:=mem}
    have ex : execute gatherOne 6 g=some f:=by simp [execute,step,gatherOne,g,r,ix,f,i',mem,one,cut]
    refine ⟨7+6,f,by rw [execute_add,first,Option.bind_some,ex],rfl,by decide,?_,?_,?_,?_,?_,?_,frame,?_⟩
    all_goals first | (intros;solve | simp_all [f,g,ix,i',mem,pick,le_of_not_gt cut])

end NLARootAssemblyGridCompact
end
