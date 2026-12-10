module

public import SpectralRegularisation.Implementation.RootSeedPrefixCoefficientTargetWork

@[expose] public section

/-! Original reduction data and all protected source matrices survive any
later allocation with the proved permanent-target frame. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPrefixCoefficientTarget
open DeterministicSpectralRegularisation NLARootSeedKrylovWordBridge
  NLARootSeedPrefixTargetData NLARootSeedPrefixReductionData
open scoped Matrix.Norms.L2Operator

theorem Result.transfer {q R : ℕ} {initial coefficient before after : MachineState}
    (h : Result q R initial coefficient before) (hf : Frame before after) : Result q R initial coefficient after := by
  have h16 := hf.indices 16 (by unfold StableIndex;omega)
  have h17 := hf.indices 17 (by unfold StableIndex;omega)
  have h18 := hf.indices 18 (by unfold StableIndex;omega)
  have h23 := hf.indices 23 (by unfold StableIndex;omega)
  have hm (base : ℕ) (hs : base+2*(initial.indices 0*initial.indices 0) ≤ before.indices 31) :
      matrixWords (initial.indices 0) base after.memory=matrixWords (initial.indices 0) base before.memory :=
    NLARootSeedInverseMachine.matrix_below _ _ _ before after hs hf.memory_prefix
  refine ⟨h.coefficient_output,h.target.transfer hf,?_,?_,h.coefficient_norm,?_⟩
  · rw [h16,h17,h18,h23]
    exact data_memory_transfer h.reduction (hm _ h.spans.1) (hm _ h.spans.2.1) (hm _ h.spans.2.2.1) (hm _ h.spans.2.2.2)
  · rw [h16,hm _ h.spans.1]
    exact h.source_norm
  · rw [h16,h17,h18,h23]
    exact ⟨h.spans.1.trans hf.frontier,h.spans.2.1.trans hf.frontier,
      h.spans.2.2.1.trans hf.frontier,h.spans.2.2.2.trans hf.frontier⟩

end NLARootSeedPrefixCoefficientTarget
end
