module

public import SpectralRegularisation.Implementation.RootSeedCoefficientDataWork
public import SpectralRegularisation.Implementation.RootSeedRealPrecisionExecutionWork
public import SpectralRegularisation.Implementation.RootSeedNormalizedRootExecutionWork
public import SpectralRegularisation.Implementation.RootSeedExactJitterExecutionWork

@[expose] public section

/-! Persistent data and direct word consequences for the executed seed pole
pipeline. Existing stage contracts supply every execution; these lemmas only
connect their proved memory and metadata guarantees. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPolePipelineFrames
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedKrylovWordBridge NLARootSeedRowUpdateMachine
open scoped BigOperators

theorem precision_data {initial final : MachineState} (hData : CoefficientData initial)
    (h : NLARootSeedRealPrecisionExecution.Result initial final) : CoefficientData final := by
  apply hData.prefix_transfer h.dimension
    (h.index_frame 16 (by decide)) (h.index_frame 26 (by decide))
    (h.index_frame 29 (by decide)) (h.index_frame 30 (by decide))
  · rw [h.index_frame 31 (by decide)]
  · intro a ha
    exact congrFun h.memory a

theorem precision_matrix {initial final : MachineState}
    (h : NLARootSeedRealPrecisionExecution.Result initial final) :
    matrixWords (initial.indices 0) (final.indices 16) final.memory=
      matrixWords (initial.indices 0) (initial.indices 16) initial.memory := by
  rw [h.index_frame 16 (by decide),h.memory]

theorem precision_bits {initial final : MachineState}
    (h : NLARootSeedRealPrecisionExecution.Result initial final) :
    final.indices 4500=NLARootSeedActualRootBounds.seedBits (final.indices 0) (final.indices 91010) := by
  unfold NLARootSeedActualRootBounds.seedBits
  rw [h.dimension,h.level]
  exact h.precision

theorem normalized_word_norm {n bits : ℕ} {p : ℂ[X]} {initial final : MachineState}
    (h : NLARootSeedNormalizedRootExecution.Result n bits p initial final) (i : Fin n) :
    ‖readComplex final.memory (final.indices 91051) i‖ ≤ 5/2 := by
  obtain ⟨values,hWords,hNorm,hError⟩ := h.nodes
  rw [hWords i i.isLt]
  exact hNorm i

theorem normalized_word_error {n bits : ℕ} {p : ℂ[X]} {initial final : MachineState}
    (h : NLARootSeedNormalizedRootExecution.Result n bits p initial final) :
    NLARootResidualCover.coefficientNorm (p-∏ i : Fin n,
      (X-C (readComplex final.memory (final.indices 91051) i))) ≤ (2:ℝ)^n*(1/2:ℝ)^bits := by
  obtain ⟨values,hWords,hNorm,hError⟩ := h.nodes
  have heq : (∏ i : Fin n,(X-C (readComplex final.memory (final.indices 91051) i)))=
      ∏ i : Fin n,(X-C (2*values i)) := by
    apply Finset.prod_congr rfl
    intro i hi
    rw [hWords i i.isLt]
  rw [heq]
  exact hError

theorem jitter_data {initial final : MachineState} (hData : CoefficientData initial)
    (hCache : initial.indices 91000=initial.indices 0)
    (h : NLARootSeedExactJitter.Result initial final) : CoefficientData final := by
  apply hData.prefix_transfer (h.dimension.trans hCache)
    (h.index_frame 16 (by decide) (by decide))
    (h.index_frame 26 (by decide) (by decide))
    (h.index_frame 29 (by decide) (by decide))
    (h.index_frame 30 (by decide) (by decide))
  · rw [h.index_frame 31 (by decide) (by decide)]
  · intro a ha
    exact congrFun h.memory a

end NLARootSeedPolePipelineFrames
end
