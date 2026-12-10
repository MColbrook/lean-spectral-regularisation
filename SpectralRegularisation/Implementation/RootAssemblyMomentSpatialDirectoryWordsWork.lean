module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialDirectoryReserveWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryStoreRealWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryIndexFieldsWork
public import SpectralRegularisation.Implementation.RootBatchDirectoryRealFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Packed

def liveCellFields:List (ℕ×ℕ):=[(0,190480),(1,132810),(2,190482),(3,132701),
  (4,132811),(5,132812),(6,132813),(7,132814),(11,191000)]
def gramRecordFields:List (ℕ×ℕ):=liveCellFields++[(9,190521),(10,190345)]
def routeCellRecord (side:Bool):List Assignment:=[.literal 190529 12,.literal 190528 0,
  .mul 190527 190345 190522,.add 190527 190527 190521,.mul 190527 190529 190527,
  .add 133005 (gramDirectoryPort side) 190527]
def recordOf (side:Bool)(a:MachineState):ℕ:=descriptorAddress (a.indices (gramDirectoryPort side)) (a.indices 190522) (a.indices 190345) (a.indices 190521)

theorem route_cell_record (side:Bool)(a:MachineState)(pc:a.pc=0):
    let f:=run (routeCellRecord side) a
    execute (program (routeCellRecord side)) 6 a=some f ∧ Halted (program (routeCellRecord side)) f ∧
      f.indices 133005=recordOf side a ∧ f.indices 190528=0 ∧ f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ i,i∉[133005,190527,190528,190529] → f.indices i=a.indices i):=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct (routeCellRecord side) a pc
  refine ⟨ex,hh,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;>simp [f,routeCellRecord,recordOf,gramDirectoryPort,descriptorAddress,run,applyAssignment,destination,value]
  · cases side <;>simp [f,routeCellRecord,run,applyAssignment,destination,value,gramDirectoryPort]
  · intro i hi;apply run_index_outside;intro z hz eq
    have no:i∉(routeCellRecord side).map destination:=by simpa [routeCellRecord,destination,or_assoc,or_comm,or_left_comm] using hi
    exact no (List.mem_map.mpr ⟨z,hz,eq.symm⟩)

end NLARootBatch.MomentConstruction
end
