module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSweepRadixWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentAllCellProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramRankStepWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLANaturalIndexCode NLABalancedRecoveryStageSequence
def productRankStep (side:Bool):=sequenceProgram (sequenceProgram prepareSpatialRank (spatialBranch (cellProducts side))) (program bumpRank)
def productSweep (side:Bool):=indexedSpatialSweep (productRankStep side)
def finishProductSlab:List Assignment:=[.literal 192209 0,.add 31 192203 192209]
def allSpatialProducts (side:Bool):=sequenceProgram (productSweep side) (program finishProductSlab)
theorem finish_product_slab (s:MachineState)(pc:s.pc=0):
    let f:=run finishProductSlab s
    execute (program finishProductSlab) 2 s=some f ∧ Halted (program finishProductSlab) f ∧
      f.indices 31=s.indices 192203 ∧ f.memory=s.memory ∧ f.registers=s.registers ∧
      ∀i,i≠31 → i≠192209 → f.indices i=s.indices i:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct finishProductSlab s pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _,?_⟩
  · simp [f,finishProductSlab,run,applyAssignment,destination,value]
  · intro i aa bb;simp [f,finishProductSlab,run,applyAssignment,destination,value,Function.update_apply,aa,bb]
end NLARootBatch.MomentConstruction
end
