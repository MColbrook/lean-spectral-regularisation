module


public import SpectralRegularisation.Implementation.RootAssemblyGridPickWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridSelect
open DeterministicSpectralRegularisation

def rowStart : Program :=
  [.indexLiteral 14 1 1,.indexAdd 21 17 17 2,.indexAdd 21 21 14 3,.indexLiteral 20 0 4,
   .indexToReal 12 21 5,.literal 14 1 6,.indexToReal 15 17 7,.literal 8 0 8,
   .sub 8 8 15 9,.halt]

theorem row_start (s : MachineState) :
    ∃ f,execute rowStart 9 {s with pc:=0}=some f ∧ Halted rowStart f ∧
      f.indices 14=1 ∧ f.indices 20=0 ∧ f.indices 21=2*s.indices 17+1 ∧
      (∀ j,j≠14 → j≠20 → j≠21 → f.indices j=s.indices j) ∧
      f.registers 8=-(s.indices 17:ℝ) ∧ f.registers 12=2*(s.indices 17:ℝ)+1 ∧
      f.registers 14=1 ∧ (∀ j,22≤j → f.registers j=s.registers j) ∧ f.memory=s.memory := by
  refine ⟨_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals intros <;> simp_all [Function.update_apply,two_mul] <;> split_ifs <;> first | rfl | omega

def columnStart : Program :=
  [.copy 8 13 1,.literal 12 1 2,.indexLiteral 20 0 3,.indexToReal 15 17 4,
   .literal 9 0 5,.sub 9 9 15 6,.halt]

theorem column_start (s : MachineState) :
    ∃ f,execute columnStart 6 {s with pc:=0}=some f ∧ Halted columnStart f ∧
      f.indices 20=0 ∧ (∀ j,j≠20 → f.indices j=s.indices j) ∧
      f.registers 8=s.registers 13 ∧ f.registers 9=-(s.indices 17:ℝ) ∧ f.registers 12=1 ∧
      f.registers 14=s.registers 14 ∧ (∀ j,22≤j → f.registers j=s.registers j) ∧ f.memory=s.memory := by
  refine ⟨_,rfl,rfl,?_,?_,?_,?_,?_,?_,?_,rfl⟩
  all_goals intros <;> simp_all [Function.update_apply] <;> split_ifs <;> first | rfl | omega

end NLARootAssemblyGridSelect
end
