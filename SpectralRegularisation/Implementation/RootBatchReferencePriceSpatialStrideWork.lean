module

public import SpectralRegularisation.Implementation.RootBatchReferenceMaterializeSpatialLevelsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceHeapAllocationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLANaturalIndexCode
def startSpatialStride:List Assignment:=[.literal 190511 1,.add 190380 190490 190511,.literal 190381 2]
def publishSpatialStride:List Assignment:=[.literal 190511 0,.add 190425 190382 190511,.add 190365 190384 190511,
  .literal 190512 6,.mul 190492 190512 190490,.add 190492 190492 190365,.add 190492 190492 190365]
def priceSpatialStride:=sequenceProgram (program startSpatialStride) (sequenceProgram gridLogProgram (program publishSpatialStride))
def strideChanges (k:ℕ):Prop:=k∈[190511,190512,190380,190381,190382,190383,190384,190385,190425,190365,190492]
theorem publish_spatial_stride (a:MachineState) (pc:a.pc=0) (n:ℕ) (dim:a.indices 190490=n):
    let H:=Nat.clog 2 (n+1)
    ∃ f,execute priceSpatialStride (4*H+17) a=some f ∧ Halted priceSpatialStride f ∧
      f.indices 190425=H ∧ f.indices 190365=2^H ∧ f.indices 190492=levelStorageWords n ∧
      f.memory=a.memory ∧ f.registers=a.registers ∧ ∀ k,¬strideChanges k → f.indices k=a.indices k:=by
  intro H
  obtain ⟨initial,hi,_⟩:=program_correct startSpatialStride a pc
  let b:={run startSpatialStride a with pc:=0}
  have base:b.indices 190381=2:=by simp [b,startSpatialStride,run,applyAssignment,destination,value]
  have arg:b.indices 190380=n+1:=by simp [b,startSpatialStride,run,applyAssignment,destination,value,dim]
  obtain ⟨g,ex,hg,ceil,_,power,gm,gr,gi⟩:=execute_grid_log b rfl 2 (n+1) base arg (by decide)
  let e:={g with pc:=0}
  obtain ⟨last,hl,_⟩:=program_correct publishSpatialStride e rfl
  have m:e.indices 190490=n:=(gi 190490 (by decide)).trans (by simpa [b,startSpatialStride,run,applyAssignment,destination,value] using dim)
  have height:e.indices 190382=H:=ceil
  have leaves:e.indices 190384=2^H:=power
  have execAll:=execute_sequence _ _ _ _ _ _ _ initial hi (execute_sequence _ _ _ _ _ _ _ ex hg last)
  change execute priceSpatialStride (3+1+(4*H+5+1+7)) a=_ at execAll
  rw [show 3+1+(4*H+5+1+7)=4*H+17 by omega] at execAll
  refine ⟨_,execAll,halted_sequence _ _ _ (halted_sequence _ _ _ hl),?_,?_,?_,?_,?_,?_⟩
  · change (run publishSpatialStride e).indices 190425=_;simp [publishSpatialStride,NLANaturalIndexCode.run,applyAssignment,destination,value,height]
  · change (run publishSpatialStride e).indices 190365=_;simp [publishSpatialStride,NLANaturalIndexCode.run,applyAssignment,destination,value,leaves]
  · change (run publishSpatialStride e).indices 190492=_;simp [publishSpatialStride,NLANaturalIndexCode.run,applyAssignment,destination,value,leaves,m,levelStorageWords,H];omega
  · exact (run_memory _ _).trans (gm.trans (run_memory _ _))
  · exact (run_reals _ _).trans (gr.trans (run_reals _ _))
  · intro k no;simp [strideChanges] at no
    have before:b.indices k=a.indices k:=by simp [b,startSpatialStride,NLANaturalIndexCode.run,applyAssignment,destination,value,Function.update_apply,no]
    change (NLANaturalIndexCode.run publishSpatialStride e).indices k=_
    simp [publishSpatialStride,NLANaturalIndexCode.run,applyAssignment,destination,value,Function.update_apply,no]
    exact (gi k (by omega)).trans before
end NLARootBatch.MomentGeometry
end
