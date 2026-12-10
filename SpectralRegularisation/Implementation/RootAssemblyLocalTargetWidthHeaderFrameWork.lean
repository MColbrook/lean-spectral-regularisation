module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetRankDispatchWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetMeasuredFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open DeterministicSpectralRegularisation NLANaturalIndexCode NLARootBatch.MomentConstruction
theorem width_header_frame(a:MachineState):
    let c:MachineState:={run widthArgs a with pc:=0}
    MeasurementFrame a c ∧ c.indices 31=a.indices 31 ∧ c.memory=a.memory ∧
      ∀side,c.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=by
  intro c
  have top:c.indices 31=a.indices 31:=(local_width_args a).2.2.2.2.2
  have mem:c.memory=a.memory:=run_memory _ _
  have re:c.registers=a.registers:=run_reals _ _
  have akeys:∀j∈measuredSourceKeys,j∉widthArgs.map destination:=by decide +kernel
  have skeys:∀j∈savedHierarchyKeys,j∉widthArgs.map destination:=by decide +kernel
  have outside(j:ℕ)(h:j∉widthArgs.map destination):c.indices j=a.indices j:=by
    change (run widthArgs a).indices j=a.indices j
    apply run_index_outside;intro op hit bad
    exact h (List.mem_map.mpr ⟨op,hit,bad.symm⟩)
  exact ⟨⟨top.ge,fun y _=>congrFun mem y,fun j h=>outside j (akeys j h),
    fun j h=>outside j (skeys j h),fun j _=>congrFun re j⟩,top,mem,fun side=>outside _ (by cases side <;>decide)⟩
end NLARootBatch.LocalTarget
end
