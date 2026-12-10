module

public import SpectralRegularisation.Implementation.RootSeedTriangularDualWork
public import SpectralRegularisation.Implementation.RootSeedTriangularProductStepWork

@[expose] public section

/-! Later matrix outputs follow U and W. Their prefix frames retain the
actual GS columns, the already written U/W, and their algebraic meanings. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTriangularProductData
open DeterministicSpectralRegularisation Matrix NLAMatrixMemoryRefinement
  NLARootSeedTriangularCache NLARootSeedTriangularState NLARootSeedTriangularViews
  NLARootSeedPhysicalGramVector NLARootSeedGramMatrices

theorem dual_transfer (n source output boundary : ℕ) (initial input final : MachineState)
    (h : NLARootSeedTriangularDual.Result n source output initial input)
    (hBoundary : output+6*(n*n)+4*n ≤ boundary)
    (hMemory : ∀ a,a < boundary → final.memory a=input.memory a)
    (hCache : Cache initial final)
    (hStorage : Storage n output (output+2*(n*n)+4*n) final)
    (hFrame : Frame output (output+10*(n*n)+4*n) input final) :
    NLARootSeedTriangularDual.Result n source output initial final := by
  have hc : outputColumn n output final.memory=outputColumn n output input.memory := by
    funext i
    exact output_column_prefix_eq n output boundary final.memory input.memory (by omega) hMemory i
  refine ⟨hCache,hStorage,h.basis.prefix_transfer (by omega) hMemory,?_,?_,h.frame.trans hFrame⟩
  · rw [hc,readMatrix_prefix_eq n (output+2*(n*n)+4*n) boundary final.memory input.memory (by omega) hMemory]
    exact h.unitary
  · rw [hc,readMatrix_prefix_eq n (output+4*(n*n)+4*n) boundary final.memory input.memory (by omega) hMemory]
    exact h.dual

structure Result (n source output : ℕ) (initial final : MachineState) : Prop
    extends NLARootSeedTriangularDual.Result n source output initial final where
  triangular : readMatrix final.memory (output+8*(n*n)+4*n) n=
    conjugated (readMatrix initial.memory (initial.indices 34) n) (outputColumn n output final.memory)

end NLARootSeedTriangularProductData
end
