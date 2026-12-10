module

public import SpectralRegularisation.Implementation.RootSeedColumnNormalizationRoundWork

@[expose] public section

/-! Previous columns, dual rows and factors survive each actual next row.
All frames follow from the three disjoint physical write intervals. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedColumnNormalizationFrames
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLARootSeedColumnNormalizationMemory

theorem earlier_word_bound (n base k j i : ℕ) (hk : k < j) (hi : i < n) :
    base+2*n*k+2*i+1 < base+2*n*j := by
  have h:=Nat.mul_le_mul_left (2*n) (show k+1 ≤ j by omega)
  nlinarith

theorem previous_right_word (n source output dual factors k j : ℕ)
    (before after : MachineState)
    (h : NLARootSeedColumnNormalizationRound.Result n source output dual factors j before after)
    (hk : k < j) (hj : j < n) (hOD : output+2*(n*n) ≤ dual)
    (hDF : dual+2*(n*n) ≤ factors) (i : ℕ) (hi : i < n) :
    readComplex after.memory (output+2*n*k) i=readComplex before.memory (output+2*n*k) i := by
  have hBefore:=earlier_word_bound n output k j i hk hi
  have hTable:=row_word_bound n output k i (lt_trans hk hj) hi
  apply word_eq
  · exact h.memory _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · exact h.memory _ (Or.inl (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

theorem previous_dual_word (n source output dual factors k j : ℕ)
    (before after : MachineState)
    (h : NLARootSeedColumnNormalizationRound.Result n source output dual factors j before after)
    (hk : k < j) (hj : j < n) (hOD : output+2*(n*n) ≤ dual)
    (hDF : dual+2*(n*n) ≤ factors) (i : ℕ) (hi : i < n) :
    readComplex after.memory (dual+2*n*k) i=readComplex before.memory (dual+2*n*k) i := by
  have hBefore:=earlier_word_bound n dual k j i hk hi
  have hTable:=row_word_bound n dual k i (lt_trans hk hj) hi
  have hCurrent:=row_span n output j hj
  apply word_eq
  · exact h.memory _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))
  · exact h.memory _ (Or.inr (by omega)) (Or.inl (by omega)) (Or.inl (by omega))

theorem previous_factor (n source output dual factors k j : ℕ)
    (before after : MachineState)
    (h : NLARootSeedColumnNormalizationRound.Result n source output dual factors j before after)
    (hk : k < j) (hj : j < n) (hOD : output+2*(n*n) ≤ dual)
    (hDF : dual+2*(n*n) ≤ factors) :
    after.memory (factors+2*k)=before.memory (factors+2*k) ∧
    after.memory (factors+2*k+1)=before.memory (factors+2*k+1) := by
  have hCurrentOut:=row_span n output j hj
  have hCurrentDual:=row_span n dual j hj
  constructor
  · exact h.memory _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))
  · exact h.memory _ (Or.inr (by omega)) (Or.inr (by omega)) (Or.inl (by omega))

theorem previous_value (n source output dual factors k j : ℕ)
    (before after : MachineState)
    (h : NLARootSeedColumnNormalizationRound.Result n source output dual factors j before after)
    (hk : k < j) (hj : j < n) (hOD : output+2*(n*n) ≤ dual)
    (hDF : dual+2*(n*n) ≤ factors) :
    NLAVectorSquaredSumProgram.value n 1 (output+2*n*k) after.memory=
      NLAVectorSquaredSumProgram.value n 1 (output+2*n*k) before.memory := by
  apply NLAVectorNormalizationAlgebra.value_congr
  intro i hi
  simpa only [one_mul] using previous_right_word n source output dual factors k j before after h hk hj hOD hDF i hi

end NLARootSeedColumnNormalizationFrames
end
