module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationAlgebraWork

@[expose] public section

/-! Intended meaning of the physical normalized basis and dual.
These statements use the source-first boundary reviewed before execution
work. No orthogonality or eigenvector change is introduced by the scalings. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalization
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree
  NLAMatrixMemoryRefinement NLARootSeedPhysicalGramVector
  NLARootSeedColumnNormalizationAlgebra

theorem Result.matrix_identities {initial final : MachineState} (h : Result initial final) :
    outputX initial final=sourceX initial*diagonal (fun j : Fin (initial.indices 0) =>
      (((factor final j)⁻¹:ℝ):ℂ)) ∧
    outputY initial final=diagonal (fun j : Fin (initial.indices 0) =>
      ((factor final j:ℝ):ℂ))*sourceY initial := by
  constructor
  · ext i j
    simpa only [Matrix.mul_diagonal,Complex.ofReal_inv,div_eq_mul_inv] using h.right_words i j
  · ext i j
    simpa only [Matrix.diagonal_mul] using h.dual_words i j

theorem Result.scale_comparison {initial final : MachineState} (h : Result initial final)
    (j : Fin (initial.indices 0)) :
    ‖matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j‖  ≤  factor final j ∧
    factor final j  ≤  (9/8:ℝ)*‖matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j‖ := by
  have hc : ((factor final j:ℝ):ℂ)  ≠  0 := by exact_mod_cast (h.factor_positive j).ne'
  have hv : matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j=
      (((factor final j:ℝ):ℂ)) • matrixColumn (initial.indices 0) (final.indices 91088) final.memory j := by
    rw [NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix,
      NLASeedEigenvectorGramBridge.matrixColumn_eq_readMatrix]
    apply PiLp.ext
    intro i
    change sourceX initial i j=((factor final j:ℝ):ℂ)*outputX initial final i j
    rw [h.right_words]
    field_simp [hc]
  have hn : ‖matrixColumn (initial.indices 0) (initial.indices 91084) initial.memory j‖=
      factor final j*‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖ := by
    rw [hv,norm_smul]
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (h.factor_positive j)]
  have hw:=h.column_window j
  have hu:=mul_le_mul_of_nonneg_left hw.2 (le_of_lt (h.factor_positive j))
  have hl:=mul_le_mul_of_nonneg_left hw.1 (le_of_lt (h.factor_positive j))
  constructor <;> nlinarith

theorem Result.paper_column_window {initial final : MachineState} (h : Result initial final)
    (j : Fin (initial.indices 0)) :
    (1/2:ℝ)  ≤  ‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖ ∧
    ‖matrixColumn (initial.indices 0) (final.indices 91088) final.memory j‖  ≤  1 := by
  have hw:=h.column_window j
  exact ⟨by linarith [hw.1],hw.2⟩

theorem Result.preserves_diagonalization {initial final : MachineState} (h : Result initial final)
    (hBspan : initial.indices 91086+2*(initial.indices 0*initial.indices 0)  ≤  initial.indices 31)
    (hValues : initial.indices 91081+2*initial.indices 0  ≤  initial.indices 31)
    (hB : readMatrix initial.memory (initial.indices 91086) (initial.indices 0)=
      sourceX initial*diagonal (fun j : Fin (initial.indices 0) =>
        readComplex initial.memory (initial.indices 91081) j)*sourceY initial) :
    readMatrix final.memory (final.indices 91086) (initial.indices 0)=
      outputX initial final*diagonal (fun j : Fin (initial.indices 0) =>
        readComplex final.memory (final.indices 91081) j)*outputY initial final := by
  have hBP : final.indices 91086=initial.indices 91086 :=
    h.high_indices 91086 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)
  have hVP : final.indices 91081=initial.indices 91081 :=
    h.high_indices 91081 (by decide) (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide)
  have hm : readMatrix final.memory (initial.indices 91086) (initial.indices 0)=
      readMatrix initial.memory (initial.indices 91086) (initial.indices 0) :=
    NLARootSeedTriangularViews.readMatrix_prefix_eq _ _ _ _ _ hBspan (fun a ha => h.memory a (Or.inl ha))
  have hv : (fun j : Fin (initial.indices 0) => readComplex final.memory (initial.indices 91081) j)=
      (fun j : Fin (initial.indices 0) => readComplex initial.memory (initial.indices 91081) j) := by
    funext j
    exact NLARootSeedPrefixTargetData.word_prefix _ _ _ _ _ hValues
      (fun a ha => h.memory a (Or.inl ha)) j.val j.is_lt
  rw [hBP,hm,hVP,hv,hB,h.matrix_identities.1,h.matrix_identities.2]
  symm
  exact diagonalization_rescaled (sourceX initial) (sourceY initial) _ _ h.factor_positive

end NLARootSeedColumnNormalization
end
