module

public import SpectralRegularisation.Implementation.RootBatchMomentAtlasHeadersWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLANaturalIndexCode
def trimAtlasWorkspace (side:Bool):List Assignment:=[
  .mul 31 (atlasDimensionPort side) (atlasDimensionPort side),.add 31 31 31,.add 31 (atlasBasePort side) 31]
theorem trim_atlas_workspace (side:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (trimAtlasWorkspace side) a
    execute (program (trimAtlasWorkspace side)) 3 a=some f ∧ Halted (program (trimAtlasWorkspace side)) f ∧
    f.indices 31=a.indices (atlasBasePort side)+2*(a.indices (atlasDimensionPort side))^2 ∧
    f.memory=a.memory ∧ f.registers=a.registers ∧ ∀i,i≠31 → f.indices i=a.indices i:=by
  intro f;obtain ⟨go,hf,_⟩:=program_correct (trimAtlasWorkspace side) a pc
  refine ⟨go,hf,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;>simp [f,trimAtlasWorkspace,run,applyAssignment,destination,value,atlasBasePort,atlasDimensionPort,pow_two,two_mul]
  · intro i hi;apply run_index_outside;intro op inList eq
    simp only [trimAtlasWorkspace,List.mem_cons,List.not_mem_nil,or_false] at inList
    rcases inList with h|h|h <;>subst op <;>exact hi eq
end NLARootBatch.MomentGeometry
end
