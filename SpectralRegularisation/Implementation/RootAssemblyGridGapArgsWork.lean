module


public import SpectralRegularisation.Implementation.RootAssemblyGridPairAddressWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyGridRadius
open DeterministicSpectralRegularisation NLANaturalIndexCode

def radiusArgs : List Assignment :=
  [.literal 96 0,.add 95 120004 96,.sub 97 0 114013,.add 42 31 96,.add 31 31 97]

theorem radius_start (s : MachineState) :
    ∃ f,execute (program radiusArgs) 5 {s with pc:=0}=some f ∧ Halted (program radiusArgs) f ∧
      f.indices 96=0 ∧ f.indices 95=s.indices 120004 ∧ f.indices 97=s.indices 0-s.indices 114013 ∧
      f.indices 42=s.indices 31 ∧ f.indices 31=s.indices 31+(s.indices 0-s.indices 114013) ∧
      (∀ j,j≠31 → j≠42 → j≠95 → j≠96 → j≠97 → f.indices j=s.indices j) ∧
      f.memory=s.memory ∧ f.registers=s.registers := by
  let g:=run radiusArgs {s with pc:=0}
  have start:=program_correct radiusArgs {s with pc:=0} rfl
  refine ⟨g,start.1,start.2.1,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _⟩
  all_goals try solve | simp [g,radiusArgs,run,applyAssignment,destination,value]
  intro j a b c d e
  apply run_index_outside radiusArgs {s with pc:=0} j
  simp [radiusArgs,destination,a,b,c,d,e]

end NLARootAssemblyGridRadius
end
