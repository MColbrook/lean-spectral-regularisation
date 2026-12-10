module

public import SpectralRegularisation.Implementation.SeedEigenvectorDirectLinearIndependentWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramVectorWork

@[expose] public section

/-! Exact ordinary-word and Euclidean-column views of the computed F.
Reuses WithLp's linear equivalence; no Gram--Schmidt execution is duplicated. -/
noncomputable section
set_option autoImplicit false
namespace NLASeedEigenvectorGramBridge
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
  NLARootSeedPhysicalGramVector NLAComplexSelectionMemory
  NLASeedEigenvectorDirectMeaning NLASeedEigenvectorDirect

theorem matrixColumn_eq_readMatrix (n source : ℕ) (memory : ℕ → ℝ) (j : Fin n) :
    matrixColumn n source memory j=
      WithLp.toLp 2 (fun i : Fin n=>readMatrix memory source n i j) := by
  apply PiLp.ext
  intro i
  simp [matrixColumn,readMatrix,NLAPolynomialDegree.readComplex,
    NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem word_columns_euclidean_linearIndependent (n source : ℕ) (memory : ℕ → ℝ)
    (h : LinearIndependent ℂ (fun j : Fin n=>fun i : Fin n=>word memory source (i.val*n+j.val))) :
    LinearIndependent ℂ (matrixColumn n source memory) := by
  let e:=(WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).symm
  have hmap : LinearIndependent ℂ (fun j : Fin n=>
      WithLp.toLp 2 (fun i : Fin n=>word memory source (i.val*n+j.val))) :=
    h.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
  change LinearIndependent ℂ (fun j : Fin n=>
    WithLp.toLp 2 (fun i : Fin n=>word memory source (i.val*n+j.val)))
  exact hmap

theorem result_euclidean_columns_linearIndependent {initial final : MachineState} (h : Result initial final)
    (hLeft : IsUnit (readMatrix initial.memory (initial.indices 29) (initial.indices 0)))
    (hDistinct : Function.Injective (fun j : Fin (initial.indices 0)=>
      word initial.memory (initial.indices 91051) j.val)) :
    LinearIndependent ℂ (matrixColumn (final.indices 0) (final.indices 91060) final.memory) :=
  word_columns_euclidean_linearIndependent _ _ _ (h.current_word_columns_linearIndependent hLeft hDistinct)

theorem result_source_span {initial final : MachineState} (h : Result initial final) :
    final.indices 91060+2*(final.indices 0*final.indices 0)=final.indices 91070 := by
  rw [h.dimension,h.output_pointer,h.live_frontier]
  omega

theorem result_euclidean_column_product {initial final : MachineState} (h : Result initial final)
    (j : Fin (initial.indices 0)) :
    matrixColumn (initial.indices 0) (final.indices 91060) final.memory j=
      WithLp.toLp 2 (fun i : Fin (initial.indices 0)=>
        (readMatrix initial.memory (initial.indices 29) (initial.indices 0)*
          descendingMatrix initial.memory (initial.indices 91051) (initial.indices 0)) i j) := by
  rw [matrixColumn_eq_readMatrix,h.product]

theorem result_metadata32_35 {initial final : MachineState} (h : Result initial final) :
    ∀ i,32 ≤ i → i ≤ 35 → final.indices i=initial.indices i := by
  intro i hi hj
  exact h.metadata i (by omega) hj (by omega)

end NLASeedEigenvectorGramBridge
end
