module

public import SpectralRegularisation.Implementation.RootBatchMomentArenaRoutingWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence

def atlasBasePort (side : Bool) : ℕ := if side then 192133 else 192130
def atlasDimensionPort (side : Bool) : ℕ := atlasBasePort side+1
def atlasSingletonPort (side : Bool) : ℕ := atlasBasePort side+2

def publishAtlasHeader (side : Bool) : List Assignment := [
  .literal 192139 0,.add (atlasBasePort side) 192100 192139,
  .add (atlasDimensionPort side) 192101 192139,.add (atlasSingletonPort side) 192104 192139]

def loadAtlasHeader (side : Bool) : List Assignment := [
  .literal 192139 0,.add 192100 (atlasBasePort side) 192139,
  .add 192101 (atlasDimensionPort side) 192139,.add 192104 (atlasSingletonPort side) 192139]

/-- Publish the three atlas coordinates in four paid natural instructions.
This copies pointers and dimensions without touching any matrix entry. -/
theorem publish_atlas_header (side : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (program (publishAtlasHeader side)) 4 a=some f ∧
      Halted (program (publishAtlasHeader side)) f ∧
      f.indices (atlasBasePort side)=a.indices 192100 ∧
      f.indices (atlasDimensionPort side)=a.indices 192101 ∧
      f.indices (atlasSingletonPort side)=a.indices 192104 ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ z,z∉[192139,atlasBasePort side,atlasDimensionPort side,atlasSingletonPort side] →
        f.indices z=a.indices z) := by
  obtain ⟨ex,hf,_⟩:=program_correct (publishAtlasHeader side) a pc
  refine ⟨run (publishAtlasHeader side) a,ex,hf,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;>simp [publishAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value]
  · cases side <;>simp [publishAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value]
  · cases side <;>simp [publishAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value]
  · intro z outside
    cases side <;>simp [atlasBasePort,atlasDimensionPort,atlasSingletonPort] at outside
    all_goals
      simp [publishAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
        run,applyAssignment,destination,value,Function.update_apply,outside.1,outside.2.1,
        outside.2.2.1,outside.2.2.2]

/-- The query program can route either preserved orientation back to the
working registers without changing either published header or RAM. -/
theorem load_atlas_header (side : Bool) (a : MachineState) (pc : a.pc=0) :
    ∃ f,execute (program (loadAtlasHeader side)) 4 a=some f ∧
      Halted (program (loadAtlasHeader side)) f ∧
      f.indices 192100=a.indices (atlasBasePort side) ∧
      f.indices 192101=a.indices (atlasDimensionPort side) ∧
      f.indices 192104=a.indices (atlasSingletonPort side) ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧
      (∀ z,z∉[192139,192100,192101,192104] → f.indices z=a.indices z) := by
  obtain ⟨ex,hf,_⟩:=program_correct (loadAtlasHeader side) a pc
  refine ⟨run (loadAtlasHeader side) a,ex,hf,?_,?_,?_,run_memory _ _,run_reals _ _,?_⟩
  · cases side <;>simp [loadAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value]
  · cases side <;>simp [loadAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value]
  · cases side <;>simp [loadAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value]
  · intro z outside
    simp at outside
    cases side <;>simp [loadAtlasHeader,atlasBasePort,atlasDimensionPort,atlasSingletonPort,
      run,applyAssignment,destination,value,Function.update_apply,outside.1,outside.2.1,
      outside.2.2.1,outside.2.2.2]
#print axioms publish_atlas_header
#print axioms load_atlas_header
end NLARootBatch.MomentConstruction
end
