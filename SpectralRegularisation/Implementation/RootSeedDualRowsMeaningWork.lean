module

public import SpectralRegularisation.Implementation.RootSeedDualRowsRootWork
public import SpectralRegularisation.Implementation.RootSeedPhysicalGramTriangularWork
public import SpectralRegularisation.Implementation.MatrixMemoryRefinementWork

@[expose] public section

/-! The physical row-scaled table is the explicit GS dual matrix.
Source squared norms are actual source words; positivity is obtained from
the preceding GS execution's checked norm window. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedDualRowsMeaning
open DeterministicSpectralRegularisation Matrix NLAPolynomialDegree NLAMatrixMemoryRefinement
  NLARootSeedPhysicalGramVector NLARootSeedGramMatrices NLAVectorSquaredSumProgram
open scoped ComplexConjugate

theorem readMatrix_entry (n base : ℕ) (memory : ℕ → ℝ) (i j : Fin n) :
    readMatrix memory base n i j = readComplex memory base (i.val*n+j.val) := by
  simp [readMatrix,readComplex,NLAMatrixBlockGather.complexWord,Nat.mul_comm]

theorem row_value_norm (n source : ℕ) (memory : ℕ → ℝ) (j : Fin n) :
    value n 1 (source+2*n*j.val) memory = ‖outputColumn n source memory j‖^2 :=
  NLAVectorProjectionEuclidean.value_norm n 1 (source+2*n*j.val) memory

theorem gs_row_values_positive (n source output : ℕ) (initial final : MachineState)
    (h : NLARootSeedPhysicalGramRoot.Result n source output initial final) :
    ∀ j,j < n → 0 < value n 1 (output+2*n*j) final.memory := by
  intro j hj
  rw [row_value_norm n output final.memory ⟨j,hj⟩]
  have hb := (h.squared_window ⟨j,hj⟩).1
  linarith

theorem row_scaled_matrix (n source destination : ℕ) (initial final : MachineState)
    (h : NLARootSeedDualRowsRoot.Result n source destination initial final) :
    readMatrix final.memory destination n =
      Matrix.diagonal (fun j : Fin n => ((value n 1 (source+2*n*j.val) initial.memory:ℝ):ℂ)⁻¹)*
        readMatrix initial.memory destination n := by
  ext i j
  rw [Matrix.diagonal_mul,readMatrix_entry,readMatrix_entry]
  have hw := h.words i.val i.is_lt j.val j.is_lt
  rw [NLARootSeedDualRowsData.row_word_shift,NLARootSeedDualRowsData.row_word_shift] at hw
  simpa [div_eq_mul_inv,mul_comm] using hw

theorem row_scaled_dual (n source destination : ℕ) (initial final : MachineState)
    (h : NLARootSeedDualRowsRoot.Result n source destination initial final)
    (hInitial : readMatrix initial.memory destination n=(columns (outputColumn n source initial.memory))ᴴ) :
    readMatrix final.memory destination n = dual (outputColumn n source initial.memory) := by
  rw [row_scaled_matrix n source destination initial final h,hInitial]
  have hd : (fun j : Fin n => ((value n 1 (source+2*n*j.val) initial.memory:ℝ):ℂ)⁻¹) =
      (fun j : Fin n => ((‖outputColumn n source initial.memory j‖^2:ℝ):ℂ)⁻¹) := by
    funext j
    rw [row_value_norm]
  rw [hd]
  rfl

end NLARootSeedDualRowsMeaning
end
