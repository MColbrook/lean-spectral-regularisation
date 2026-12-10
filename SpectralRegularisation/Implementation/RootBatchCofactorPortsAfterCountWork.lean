module

public import SpectralRegularisation.Implementation.RootBatchActualCountPublishesLabelsWork
public import SpectralRegularisation.Implementation.RootBatchAllocateIndependentTargetCoefficientsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 23000
namespace NLARootBatch.Gather
open DeterministicSpectralRegularisation NLARealRegisterFrames
theorem counted_cofactor_source_ports {a f:MachineState} {t:ℕ} (ex:execute countedWithTargetNorms t a=some f):
    ∀ k,k∈[91010,113711,113712,181210,181211] → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
theorem original_source_after_label_selection {a f:MachineState} {t:ℕ} (ex:execute labelsFromActualCount t a=some f):
    ∀ k,k∈[91010,107700,113711,113712,177003,181210,181211,184207,184208] → f.indices k=a.indices k:=by
  intro k hk;apply execute_keeps_index _ _ _ _ _ _ ex
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with h|h|h|h|h|h|h|h|h <;> subst k <;> unfold programKeepsIndex <;> decide +kernel
end NLARootBatch.Gather
end
