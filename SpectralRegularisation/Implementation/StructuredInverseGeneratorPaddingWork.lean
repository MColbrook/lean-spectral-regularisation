module

public import SpectralRegularisation.Implementation.StructuredInversePaddingDisplacementWork

@[expose] public section

set_option autoImplicit false
noncomputable section
namespace NLAStructuredInverseGeneratorPadding
open Matrix DeterministicSpectralRegularisation NLAFixedRankMatrixRecursion
  NLAMatrixPaddingMemory NLARectangularCropRoot NLAStructuredInversePaddingDisplacement
open scoped ComplexConjugate

theorem paddedU_old (n N w : ℕ) (hN : n ≤ N) (U : Matrix (Fin n) (Fin w) ℂ)
    (i : Fin n) (j : Fin w) :
    paddedU n N w hN U (paddingEquiv n N hN (.inl i)) j=U i j := by
  simp [paddedU,Matrix.submatrix]

theorem paddedU_new (n N w : ℕ) (hN : n ≤ N) (U : Matrix (Fin n) (Fin w) ℂ)
    (i : Fin (N-n)) (j : Fin w) :
    paddedU n N w hN U (paddingEquiv n N hN (.inr i)) j=0 := by
  simp [paddedU,Matrix.submatrix]

theorem paddedV_old (n N w : ℕ) (hN : n ≤ N) (V : Matrix (Fin w) (Fin n) ℂ)
    (i : Fin w) (j : Fin n) :
    paddedV n N w hN V i (paddingEquiv n N hN (.inl j))=V i j := by
  simp [paddedV,Matrix.submatrix]

theorem paddedV_new (n N w : ℕ) (hN : n ≤ N) (V : Matrix (Fin w) (Fin n) ℂ)
    (i : Fin w) (j : Fin (N-n)) :
    paddedV n N w hN V i (paddingEquiv n N hN (.inr j))=0 := by
  simp [paddedV,Matrix.submatrix]

/-- Double conjugate transpose permits right-generator column padding using
the same ordinary contiguous row-padding kernel, with all transposes charged. -/
theorem paddedU_conjTranspose (n N w : ℕ) (hN : n ≤ N) (V : Matrix (Fin w) (Fin n) ℂ) :
    (paddedU n N w hN Vᴴ)ᴴ=paddedV n N w hN V := by
  ext i j
  obtain ⟨j,rfl⟩ := (paddingEquiv n N hN).surjective j
  rcases j with j|j
  · change star (paddedU n N w hN Vᴴ (paddingEquiv n N hN (.inl j)) i)=_
    rw [paddedU_old,paddedV_old]
    simp
  · change star (paddedU n N w hN Vᴴ (paddingEquiv n N hN (.inr j)) i)=_
    rw [paddedU_new,paddedV_new]
    simp

/-- Exact ordinary word postconditions from the copy-and-zero program imply
the row-padded generator matrix; no encoded matrix is assumed as input. -/
theorem word_padding_generator (n N w source output : ℕ) (hN : n ≤ N)
    (before after : ℕ → ℝ)
    (hWords : ∀ k<2*N*w, after (output+k)=if k<2*n*w then before (source+k) else 0) :
    readRect after output N w=paddedU n N w hN (readRect before source n w) := by
  funext i j
  obtain ⟨i,rfl⟩ := (paddingEquiv n N hN).surjective i
  rcases i with i|i
  · rw [paddedU_old]
    apply Complex.ext <;> dsimp [readRect]
    all_goals
      rw [paddingEquiv_inl_value]
      have hRow := Nat.mul_le_mul_right w (Nat.succ_le_of_lt i.isLt)
      have hCol := j.isLt
      have hOld : 2*(w*i.val+j.val)+0 < 2*n*w := by nlinarith
      have hOldOne : 2*(w*i.val+j.val)+1 < 2*n*w := by nlinarith
      have hNew := Nat.mul_le_mul_right (2*w) hN
      first
      | exact (hWords _ (by nlinarith)).trans (if_pos (by nlinarith))
      | simpa only [Nat.add_assoc] using (hWords (2*(w*i.val+j.val)+1) (by nlinarith)).trans (if_pos hOldOne)
  · rw [paddedU_new]
    apply Complex.ext <;> dsimp [readRect]
    all_goals
      rw [paddingEquiv_inr_value]
      have hRow : (n+i.val+1)*w ≤ N*w := Nat.mul_le_mul_right w (by have hi:=i.isLt;omega)
      have hCol := j.isLt
      first
      | exact (hWords _ (by nlinarith)).trans (if_neg (by nlinarith))
      | simpa only [Nat.add_assoc] using (hWords (2*(w*(n+i.val)+j.val)+1) (by nlinarith)).trans (if_neg (by nlinarith))

end NLAStructuredInverseGeneratorPadding

