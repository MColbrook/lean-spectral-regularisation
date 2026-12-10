module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredFrameWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSavedHierarchyWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 30000
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed NLANaturalIndexCode
theorem saved_geometry_frame {a f:MachineState}(side:Bool)(mem:f.memory=a.memory)(re:f.registers=a.registers)
    (ix:∀i,i∉(persistentGeometryCopies side true).map destination → f.indices i=a.indices i):
    MeasurementFrame a f ∧ f.indices 31=a.indices 31 ∧ f.indices (targetCoefficientsPort (!side))=a.indices (targetCoefficientsPort (!side)) ∧
    f.indices (targetGramPort (!side))=a.indices (targetGramPort (!side)):=by
  have space:f.indices 31=a.indices 31:=ix _ (by cases side <;>decide)
  have no1:∀j∈measuredSourceKeys,j∉(persistentGeometryCopies side true).map destination:=by cases side <;>decide +kernel
  have no2:∀j∈savedHierarchyKeys,j∉(persistentGeometryCopies side true).map destination:=by cases side <;>decide +kernel
  exact ⟨⟨space.ge,fun j _=>congrFun mem j,fun j h=>ix j (no1 j h),fun j h=>ix j (no2 j h),fun j _=>congrFun re j⟩,
    space,ix _ (by cases side <;>decide),ix _ (by cases side <;>decide)⟩
end NLARootBatch.LocalTarget
end
