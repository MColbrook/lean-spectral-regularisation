module

public import SpectralRegularisation.Implementation.RootSeedNormalizedOldWork

@[expose] public section

/-! Physical post-normalization certificate. Every original seed conclusion
and original H are retained; the new basis/dual words have the paper's
column window, both inverse identities and actual B diagonalization. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedNormalizedCertificate
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement NLAPolynomialDegree
  NLARootSeedColumnNormalization
open scoped Matrix.Norms.L2Operator

def matrix (final : MachineState) (pointer : ℕ) : CMatrix (final.indices 0) :=
  readMatrix final.memory (final.indices pointer) (final.indices 0)

def nodes (final : MachineState) : Fin (final.indices 0) → ℂ :=
  fun j=>NLAPolynomialDegree.readComplex final.memory (final.indices 91081) j.val

structure Certificate (raw final : MachineState) : Prop where
  original : NLASeedOriginalCompleteCertificate.Certificate raw final
  normalized_spans : ∀ pointer,pointer=91088 ∨ pointer=91089 →
    final.indices pointer+2*(final.indices 0*final.indices 0) ≤ final.indices 31
  factors_span : final.indices 91090+2*final.indices 0 ≤ final.indices 31
  normalized_inverse : matrix final 91088*matrix final 91089=1 ∧
    matrix final 91089*matrix final 91088=1
  normalized_diagonalization : matrix final 91086=
    matrix final 91088*Matrix.diagonal (nodes final)*matrix final 91089
  normalized_condition : ‖matrix final 91088‖*‖matrix final 91089‖ ≤
    NLASeedOriginalCompleteCertificate.paperH raw
  normalized_individual : ‖matrix final 91088‖ ≤ NLASeedOriginalCompleteCertificate.paperH raw ∧
    ‖matrix final 91089‖ ≤ NLASeedOriginalCompleteCertificate.paperH raw
  column_window : ∀ j : Fin (final.indices 0),
    (1/2:ℝ) ≤ ‖NLARootSeedPhysicalGramVector.matrixColumn (final.indices 0)
      (final.indices 91088) final.memory j‖ ∧
    ‖NLARootSeedPhysicalGramVector.matrixColumn (final.indices 0)
      (final.indices 91088) final.memory j‖ ≤ 1
  factors_positive : ∀ j : Fin (final.indices 0),0 < factor final j
  factors_real : ∀ j : Fin (final.indices 0),final.memory (final.indices 91090+2*j.val+1)=0

theorem certificate_pc_transfer {raw final : MachineState} (h : Certificate raw final) (pc : ℕ) :
    Certificate raw {final with pc:=pc} := by
  exact {h with original:={h.original with}}

theorem normalization_initial_pc {seed final : MachineState}
    (h : Result {seed with pc:=0} final) : Result seed final := by
  exact {h with}

theorem normalized_certificate {raw seed final : MachineState}
    (c : NLASeedOriginalCompleteCertificate.Certificate raw seed) (h : Result seed final)
    (hn : 2 ≤ raw.indices 0) (hd : 0 < raw.registers 89) (hu : raw.registers 89 ≤ 1) :
    Certificate raw final := by
  have hN : 2 ≤ seed.indices 0 := by simpa only [c.dimension] using hn
  have hCover : 64*(seed.indices 0:ℝ)/raw.registers 89 ≤
      (2:ℝ)^(NLARootSeedRealPrecisionExecution.countLevel raw) := by
    rw [c.dimension]
    exact NLASeedOriginalCompleteMath.actual_level_cover raw
  have hRaw : ‖sourceX seed‖*‖sourceY seed‖ ≤ (51/50:ℝ)*
      NLARootSeedTriangularSubstitutionBounds.scale (seed.indices 0) 4
        (raw.registers 89/(8*(seed.indices 0:ℝ)))^(4*seed.indices 0+1) := by
    unfold sourceX sourceY
    rw [c.dimension]
    exact c.raw_condition
  have hCaps := h.same_original_H_caps hN
    (NLARootSeedRealPrecisionExecution.countLevel raw) (raw.registers 89) hd hu hCover hRaw
  dsimp only [outputX,outputY] at hCaps
  rw [c.dimension] at hCaps
  have hBspan := c.matrix_spans 91086 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hB : readMatrix seed.memory (seed.indices 91086) (seed.indices 0)=
      sourceX seed*Matrix.diagonal (fun j : Fin (seed.indices 0)=>
        NLAPolynomialDegree.readComplex seed.memory (seed.indices 91081) j.val)*sourceY seed := by
    unfold sourceX sourceY
    rw [c.dimension]
    exact c.diagonalization
  have hDiag := h.preserves_diagonalization hBspan c.nodes_span hB
  refine {
    original:=NLARootSeedNormalizedOld.original_certificate c h
    normalized_spans:=?_
    factors_span:=?_
    normalized_inverse:=?_
    normalized_diagonalization:=?_
    normalized_condition:=?_
    normalized_individual:=?_
    column_window:=?_
    factors_positive:=?_
    factors_real:=?_ }
  · intro pointer hPointer
    rcases hPointer with rfl|rfl
    · rw [h.dimension,h.x_pointer,h.frontier,h.end_pointer]
      omega
    · rw [h.dimension,h.y_pointer,h.frontier,h.end_pointer]
      omega
  · rw [h.dimension,h.factors_pointer,h.frontier,h.end_pointer]
  · unfold matrix
    rw [h.dimension]
    exact ⟨h.inverse_right,h.inverse_left⟩
  · unfold matrix nodes
    rw [h.dimension]
    exact hDiag
  · unfold matrix
    rw [h.dimension,c.dimension]
    exact hCaps.1
  · unfold matrix
    rw [h.dimension,c.dimension]
    exact hCaps.2
  · rw [h.dimension]
    exact h.paper_column_window
  · rw [h.dimension]
    exact h.factor_positive
  · rw [h.dimension]
    exact h.factor_imaginary_zero

end NLARootSeedNormalizedCertificate
end
