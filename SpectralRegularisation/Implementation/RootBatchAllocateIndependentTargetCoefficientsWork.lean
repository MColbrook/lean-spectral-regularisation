module

public import SpectralRegularisation.Implementation.RootBatchPhysicalOriginalTargetLabelsWork
public import SpectralRegularisation.Implementation.RootBatchGenuineNormalizedCofactorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.Gather
def compactTargetArgs:List Assignment:=[.literal 184240 0,.literal 184241 2,.literal 184211 1,
  .add 184205 130857 184240,.add 177010 130858 184240,.add 177004 107700 184240,
  .add 177016 181210 184240,.add 177017 181211 184240,.mul 184242 177003 184241,.add 177018 31 184242,
  .mul 184242 107700 181210,.mul 184242 184242 184241,.add 177019 177018 184242,
  .mul 184242 107700 181211,.mul 184242 184242 184241,.add 184209 177019 184242,
  .add 184210 184209 107700,.add 177011 184210 107700,.add 125 177011 184241,.add 31 125 184240,
  .add 130857 177018 184240,.add 130858 177019 184240,.literal 143010 0]
structure CompactTargetAllocation (a f:MachineState):Prop where
  labels:f.indices 184205=a.indices 130857
  nodes:f.indices 177010=a.indices 130858
  count:f.indices 177004=a.indices 107700
  rightWidth:f.indices 177016=a.indices 181210
  leftWidth:f.indices 177017=a.indices 181211
  right:f.indices 177018=a.indices 31+2*a.indices 177003
  left:f.indices 177019=f.indices 177018+2*(a.indices 107700*a.indices 181210)
  rightScales:f.indices 184209=f.indices 177019+2*(a.indices 107700*a.indices 181211)
  leftScales:f.indices 184210=f.indices 184209+a.indices 107700
  node:f.indices 177011=f.indices 184210+a.indices 107700
  scratch:f.indices 125=f.indices 177011+2
  frontier:f.indices 31=f.indices 125
  rightPanel:f.indices 130857=f.indices 177018
  leftPanel:f.indices 130858=f.indices 177019
  ordinal:f.indices 143010=0
  one:f.indices 184211=1
theorem allocate_independent_target_panels (a:MachineState) (pc:a.pc=0):
    let f:=run compactTargetArgs a
    execute (program compactTargetArgs) 23 a=some f ∧ Halted (program compactTargetArgs) f ∧
      CompactTargetAllocation a f ∧ f.memory=a.memory ∧ f.registers=a.registers:=by
  intro f;obtain ⟨ex,hh,_⟩:=program_correct compactTargetArgs a pc
  refine ⟨ex,hh,?_,run_memory _ _,run_reals _ _⟩
  constructor <;> simp [f,compactTargetArgs,run,applyAssignment,destination,value,Nat.mul_comm]
end NLARootBatch.Packed
end
