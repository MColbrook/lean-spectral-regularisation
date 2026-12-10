module

public import SpectralRegularisation.Implementation.RootOldPoleRuntimeMeaningWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceStarter
open DeterministicSpectralRegularisation NLARootOldPoleInitialRuntime NLARootOldPoleRuntimeMeaning
  NLARootOldPoleOneColumn NLARootOldPoleInitialSource NLARootOldPoleInitialGeometry
  Matrix WithLp NLAMatrixMemoryRefinement NLAIndividualMatrixVector
open scoped Matrix.Norms.L2Operator

/-- Reindex the checked runtime output at the externally named matrix dimension.
Every column, scalar and updated matrix in the result is read back from the final state. -/
theorem starter_readbacks {n q R:ℕ} {a f:MachineState} (h:Result q R a f) (dim:a.indices 0=n):
    let v:=readVector n f.memory (f.indices 17)
    let c:=f.registers 106150
    let g:=gram a f
    (∀ i,v i=(1:ℂ)/(c:ℂ)) ∧ ‖(toLp 2 v:EuclideanSpace ℂ (Fin n))‖≤1 ∧
      g=(n:ℝ)/c^2 ∧ (1/4:ℝ)≤g ∧
      (column v)ᴴ*column v=diagonal (fun _:Fin 1=>(g:ℂ)) ∧
      readMatrix f.memory (f.indices 21) n=initialMatrix (readMatrix a.memory (a.indices 91086) n)
        (readMatrix a.memory (a.indices 91088) n) (readMatrix a.memory (a.indices 91089) n)
        (a.indices 91010) (a.registers 90000) (a.registers 106180) ∧
      f.registers 106165=initialCore (readMatrix a.memory (a.indices 91088) n)
        (readMatrix a.memory (a.indices 91089) n) (a.indices 91010) (a.registers 90000) (a.registers 106180) c ∧
      f.indices 17+2*n≤f.indices 31:=by
  subst n
  exact ⟨h.flat_words,by rw [←flat_vector_eq a f];exact h.norm_window.2,
    h.gram_formula,h.gram_window.1,column_Gram h,matrix_value h,core_value h,
    (NLARootOldPoleInitialRuntimeOutputViews.output_spans h).2.1⟩
end NLARootBatch.ReferenceStarter
end
