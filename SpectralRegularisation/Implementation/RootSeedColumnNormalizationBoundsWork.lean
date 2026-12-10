module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationMeaningWork
public import SpectralRegularisation.Implementation.RootColumnScaleBoundsWork

@[expose] public section

/-! The physical normalization's exact column windows, stored factors and
dual words discharge the independently reviewed L2 basis norm bounds.
The original manuscript H and original delta/L are retained. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalization
open DeterministicSpectralRegularisation Matrix
open scoped Matrix.Norms.L2Operator

theorem Result.right_square_bound {initial final : MachineState} (h : Result initial final) :
    ‖outputX initial final‖^2 ≤ (initial.indices 0:ℝ) := by
  apply NLARootColumnScaleBounds.normalized_right_square
  intro j
  simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,outputX] using
    (h.column_window j).2

theorem Result.scaled_basis_caps {initial final : MachineState} (h : Result initial final)
    (hn : 1 ≤ initial.indices 0) :
    ‖outputX initial final‖*‖outputY initial final‖ ≤
        (9/8:ℝ)*(initial.indices 0:ℝ)*(‖sourceX initial‖*‖sourceY initial‖) ∧
      ‖outputX initial final‖ ≤ (initial.indices 0:ℝ) ∧
      ‖outputY initial final‖ ≤ (2*(initial.indices 0:ℝ))*(‖sourceX initial‖*‖sourceY initial‖) := by
  apply NLARootColumnScaleBounds.scaled_basis_caps hn (sourceX initial) (sourceY initial)
    (outputX initial final) (outputY initial final) (fun j => factor final j)
  · intro j;exact le_of_lt (h.factor_positive j)
  · intro j
    simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,sourceX] using
      (h.scale_comparison j).2
  · exact h.dual_words
  · intro j
    simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,outputX] using
      (h.column_window j).2

theorem Result.same_original_H_caps {initial final : MachineState} (h : Result initial final)
    (hn : 2 ≤ initial.indices 0) (L : ℕ) (delta : ℝ) (hd : 0 < delta) (hu : delta ≤ 1)
    (hCover : 64*(initial.indices 0:ℝ)/delta ≤ (2:ℝ)^L)
    (hRaw : ‖sourceX initial‖*‖sourceY initial‖ ≤ (51/50:ℝ)*
      NLARootSeedTriangularSubstitutionBounds.scale (initial.indices 0) 4
        (delta/(8*(initial.indices 0:ℝ)))^(4*initial.indices 0+1)) :
    ‖outputX initial final‖*‖outputY initial final‖ ≤ (2:ℝ)^((256*initial.indices 0*L)^8) ∧
      ‖outputX initial final‖ ≤ (2:ℝ)^((256*initial.indices 0*L)^8) ∧
      ‖outputY initial final‖ ≤ (2:ℝ)^((256*initial.indices 0*L)^8) := by
  apply NLARootColumnScaleBounds.same_original_H_caps hn L delta hd hu hCover
    (sourceX initial) (sourceY initial) (outputX initial final) (outputY initial final)
    (fun j => factor final j)
  · intro j;exact le_of_lt (h.factor_positive j)
  · intro j
    simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,sourceX] using
      (h.scale_comparison j).2
  · exact h.dual_words
  · intro j
    simpa only [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,outputX] using
      (h.column_window j).2
  · exact hRaw

end NLARootSeedColumnNormalization
end
