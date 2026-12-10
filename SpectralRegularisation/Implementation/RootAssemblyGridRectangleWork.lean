module


public import SpectralRegularisation.Implementation.RootAssemblyPrivateRunWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridTest
open DeterministicSpectralRegularisation


def rectangle (column : Bool) : Program :=
  [.branchLT 8 1 5 1,.branchLT 2 8 5 2,
   (if column then .branchLT 9 3 5 3 else .branchLT 9 9 5 3),
   (if column then .branchLT 4 9 5 4 else .branchLT 9 9 5 4),
   .add 0 0 5 5,.halt]

def horizontal (s : MachineState) := s.registers 1≤s.registers 8 ∧ s.registers 8≤s.registers 2
def vertical (s : MachineState) := s.registers 3≤s.registers 9 ∧ s.registers 9≤s.registers 4
def passes (col : Bool) (s : MachineState) := horizontal s ∧ (col=false ∨ vertical s)

open scoped Classical

theorem rectangle_check (col : Bool) (s : MachineState) :
    ∃ t f,execute (rectangle col) t {s with pc:=0}=some f ∧ Halted (rectangle col) f ∧ t≤5 ∧
      f.indices=s.indices ∧ f.memory=s.memory ∧
      f.registers 0=s.registers 0+(if passes col s then s.registers 5 else 0) ∧
      ∀ i,i≠0 → f.registers i=s.registers i := by
  classical
  by_cases a : s.registers 8<s.registers 1
  · refine ⟨1,{s with pc:=5},?_,?_,by decide,rfl,rfl,?_,fun _ _=>rfl⟩
    · simp [execute,step,rectangle,a]
    · cases col <;> rfl
    · simp [passes,horizontal,not_le.mpr a]
  by_cases b : s.registers 2<s.registers 8
  · refine ⟨2,{s with pc:=5},?_,?_,by decide,rfl,rfl,?_,fun _ _=>rfl⟩
    · simp [execute,step,rectangle,a,b]
    · cases col <;> rfl
    · simp [passes,horizontal,not_le.mpr b]
  have h : horizontal s:=⟨le_of_not_gt a,le_of_not_gt b⟩
  let f:={s with pc:=5,registers:=Function.update s.registers 0 (s.registers 0+s.registers 5)}
  cases col with
  | false =>
    refine ⟨5,f,?_,rfl,by decide,rfl,rfl,?_,?_⟩
    · simp [execute,step,rectangle,a,b,f]
    · simp [f,passes,h]
    · intro i ne;exact Function.update_of_ne ne _ _
  | true =>
    by_cases c : s.registers 9<s.registers 3
    · refine ⟨3,{s with pc:=5},?_,rfl,by decide,rfl,rfl,?_,fun _ _=>rfl⟩
      · simp [execute,step,rectangle,a,b,c]
      · simp [passes,vertical,not_le.mpr c]
    by_cases d : s.registers 4<s.registers 9
    · refine ⟨4,{s with pc:=5},?_,rfl,by decide,rfl,rfl,?_,fun _ _=>rfl⟩
      · simp [execute,step,rectangle,a,b,c,d]
      · simp [passes,vertical,not_le.mpr d]
    have v : vertical s:=⟨le_of_not_gt c,le_of_not_gt d⟩
    refine ⟨5,f,?_,rfl,by decide,rfl,rfl,?_,?_⟩
    · simp [execute,step,rectangle,a,b,c,d,f]
    · simp [f,passes,h,v]
    · intro i ne;exact Function.update_of_ne ne _ _

end NLARootAssemblyGridTest
end
