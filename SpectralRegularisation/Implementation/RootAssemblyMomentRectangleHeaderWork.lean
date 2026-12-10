module

public import SpectralRegularisation.Implementation.RootAssemblyMomentGramMantissaHeaderWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode

def rectArgs (side:Bool):List Assignment:=[
  .literal 187469 0,.add 185200 187462 187469,.add 185201 (mantissaPort side) 187469,
  .add 185202 190481 187469,.add 185203 190483 187469,.add 185204 31 187469,
  .literal 185205 0,.literal 185206 0,
  .mul 187467 185202 185203,.add 187467 187467 187467,.add 31 31 187467]

/-- Reserve the two planar blocks and route the physical list lengths and the selected compact source bank. -/
theorem rectangle_header (side:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (rectArgs side) a
    execute (program (rectArgs side)) 11 a=some f ∧ Halted (program (rectArgs side)) f ∧
      f.indices 185200=a.indices 187462 ∧ f.indices 185201=a.indices (mantissaPort side) ∧
      f.indices 185202=a.indices 190481 ∧ f.indices 185203=a.indices 190483 ∧ f.indices 185204=a.indices 31 ∧
      f.indices 185205=0 ∧ f.indices 185206=0 ∧ f.indices 31=a.indices 31+2*(a.indices 190481*a.indices 190483) ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ i, i∉(rectArgs side).map destination → f.indices i=a.indices i):=by
  intro f
  obtain ⟨ex,hh,_⟩:=program_correct (rectArgs side) a pc
  refine ⟨ex,hh,?_,?_,?_,?_,?_,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  all_goals try (solve | cases side <;>simp [f,run,rectArgs,mantissaPort,applyAssignment,destination,value,two_mul])
  intro i hi
  apply run_index_outside;intro z hz eq;exact hi (List.mem_map.mpr ⟨z,hz,eq.symm⟩)
end NLARootBatch.MomentConstruction
end
