module

public import SpectralRegularisation.Implementation.BatchedCoreArbitraryOrderSetupWork
public import SpectralRegularisation.Implementation.BatchedCoreArbitraryCropWork
public import SpectralRegularisation.Implementation.BatchedCoreStoppedCacheWork

@[expose] public section

noncomputable section
namespace NLABatchedCoreArbitraryCropSetup
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedCoreTwoProductData NLABatchedCoreArbitraryOrderData NLABatchedCoreArbitraryOrderSetup
open NLABatchedCoreStoppedCache NLABatchedCoreArbitraryCrop

def cropAssignments : List Assignment := [
  .literal 27901 2,.mul 27902 27506 27901,.add 27507 26014 27902,
  .add 0 27402 27900,.add 1 27402 27900,.literal 2 1,
  .add 3 27406 27900,.add 4 27406 27900,.literal 5 0,.literal 6 0,
  .add 7 27506 27900,.literal 8 0,.mul 9 27402 27506,.literal 10 1,.literal 11 0,
  .mul 27903 27502 27901,.add 15 26012 27903,.add 16 27507 27900]

theorem crop_inputs (L : Layout) (N depth : ℕ) (s : MachineState)
    (hp : PaddedCached L N depth s) (hc : RootCached (core L N) s) :
    NLABatchedPolynomialWindowData.Inputs
      (cropPanel L.beta (L.outputCount+gap L N) L.outputCount (gap L N)
        (core L N).output (finalBase L N)) (run cropAssignments s) := by
  constructor <;> simp [cropAssignments,run,applyAssignment,destination,value,cropPanel,
    hp.raw.beta,hp.raw.outputCount,hp.raw.zero,hp.outputCount,hp.gap,
    hc.output_eq,hc.arena_eq,finalBase]
  all_goals try dsimp only [core,NLABatchedCoreStoppedAllocationData.allocated,padded]
  all_goals ring

theorem crop_source_before (L : Layout) (N : ℕ) :
    (core L N).output+2*gap L N+
      2*(L.beta*(L.outputCount+gap L N)+L.outputCount) ≤ finalBase L N := by
  dsimp only [finalBase,core,NLABatchedCoreStoppedAllocationData.allocated,
    NLABatchedCoreStoppedAllocationData.arena,padded]
  omega

theorem crop_high (s : MachineState) (i : ℕ) (hi : 28000 ≤ i) :
    (run cropAssignments s).indices i=s.indices i := by
  apply run_index_outside
  intro a ha
  have h : ∀ a∈cropAssignments,destination a<28000 := by simp [cropAssignments,destination]
  have hd:=h a ha
  omega

end NLABatchedCoreArbitraryCropSetup
