module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyClearWork

@[expose] public section

/-! Frames and exact zero coefficient from the actually cleared physical
table. No nominal proxy or coefficient correctness certificate is an input. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation

theorem zero_matrix_of_words (n base : ℕ) (memory : ℕ → ℝ)
    (hz : ∀ j : ℕ,j < 2*(n*n) → memory (base+j)=0) :
    NLAMatrixMemoryRefinement.readMatrix memory base n=0 := by
  ext i j
  have hMul:=Nat.mul_le_mul_left n (Nat.succ_le_of_lt i.isLt)
  have hCell : n*i.val+j.val < n*n := by
    rw [Nat.mul_succ] at hMul
    omega
  apply Complex.ext
  · change memory (base+2*(n*i.val+j.val))=0
    exact hz _ (by omega)
  · change memory (base+2*(n*i.val+j.val)+1)=0
    simpa only [Nat.add_assoc] using hz (2*(n*i.val+j.val)+1) (by omega)

theorem output_values {n : ℕ} {initial ready final : MachineState}
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final) :
    final.indices 0=n ∧ final.indices 1=initial.indices 1 ∧ final.indices 2=initial.indices 2 ∧
      final.indices 4500=initial.indices 4500 ∧
      final.indices 31=initial.indices 31+2*(n*n) ∧
      final.indices 118000=initial.indices 31 ∧ final.indices 118001=initial.indices 110010 ∧
      final.indices 118002=initial.indices 110011 := by
  refine ⟨(hp.indices 0 (Or.inl (by decide))).trans hc.dimension,
    (hp.indices 1 (Or.inl (by decide))).trans hc.right_rank,
    (hp.indices 2 (Or.inl (by decide))).trans hc.left_rank,?_,
    (hp.indices 31 (Or.inl (by decide))).trans hc.frontier,
    (hp.indices 118000 (Or.inl (by decide))).trans hc.error_pointer,
    (hp.indices 118001 (Or.inl (by decide))).trans hc.column_pointer,
    (hp.indices 118002 (Or.inl (by decide))).trans hc.row_pointer⟩
  exact (hp.indices 4500 (Or.inl (by decide))).trans
    (hc.indices 4500 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (Or.inl (by decide)))

theorem output_memory {n : ℕ} {initial ready final : MachineState}
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final)
    (a : ℕ) (ha : a < initial.indices 31 ∨ initial.indices 31+2*(n*n) ≤ a) :
    final.memory a=initial.memory a :=
  (congrFun hp.memory a).trans (hc.memory a ha)

theorem output_high_indices {n : ℕ} {initial ready final : MachineState}
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final)
    (i : ℕ) (hi : 90000 ≤ i) (hPub : i < 118000 ∨ 118200 ≤ i)
    (hOwn : i < 124000 ∨ 124200 ≤ i) : final.indices i=initial.indices i :=
  (hp.indices i (by omega)).trans (hc.indices i (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) hOwn)

theorem output_metadata {n : ℕ} {initial ready final : MachineState}
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final)
    (i : ℕ) (hi : 15 ≤ i) (hj : i ≤ 35) (h31 : i≠31) : final.indices i=initial.indices i := by
  apply (hp.indices i (Or.inl (by omega))).trans
  by_cases h15 : i=15
  · subst i;exact hc.source15
  by_cases h16 : i=16
  · subst i;exact hc.source16
  exact hc.indices i (by omega) h15 h16 h31 (by omega) (by omega) (by omega) (Or.inl (by omega))

theorem output_reals {n : ℕ} {initial ready final : MachineState}
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final)
    (i : ℕ) (hi : 1 ≤ i) (h20 : i≠20) (h21 : i≠21) (hout : i < 118000 ∨ 118200 ≤ i) :
    final.registers i=initial.registers i :=
  (hp.registers i hout h20 h21).trans (hc.reals i hi)

theorem output_zero {n : ℕ} {initial ready final : MachineState}
    (hc : Cleared n initial ready) (hp : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final) :
    (∀ j : ℕ,j < 2*(n*n) → final.memory (initial.indices 31+j)=0) ∧
      NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 118000) n=0 ∧
      NLAExponentialWeightCoefficientProgram.coefficientInput final=0 := by
  have hz : ∀ j : ℕ,j < 2*(n*n) → final.memory (initial.indices 31+j)=0 := by
    intro j hj
    rw [hp.memory]
    exact hc.zero_words j hj
  have hMatrix : NLARootDirectPenaltyCoefficient.matrix {ready with pc:=0}=0 := by
    unfold NLARootDirectPenaltyCoefficient.matrix NLARootDirectPenaltyCoefficient.order
    change NLAMatrixMemoryRefinement.readMatrix ready.memory (ready.indices 118000) (ready.indices 0)=0
    rw [hc.dimension,hc.error_pointer]
    exact zero_matrix_of_words n (initial.indices 31) ready.memory hc.zero_words
  refine ⟨hz,?_,?_⟩
  · rw [(output_values hc hp).2.2.2.2.2.1]
    exact zero_matrix_of_words n (initial.indices 31) final.memory hz
  · exact hp.value.trans (by
      simp only [NLARootDirectPenaltyCoefficient.coefficient,hMatrix,Matrix.conjTranspose_zero,
        Matrix.zero_mul,Matrix.trace_zero,mul_zero])

end NLARootFirstIndividualPenalty
end
