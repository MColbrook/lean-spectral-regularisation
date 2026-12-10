module

public import SpectralRegularisation.Implementation.RootGeneralCandidateAuxiliaryWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork

@[expose] public section

/-! Reinterpret three adjacent row-major blocks with row counts 1, r, 1.
The order agrees with the equivalence in the accepted displacement identity.
The same address calculation applies to the transpose of the left factor. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralGenerator
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData
  NLARootGeneralCandidate NLAStructuredCorrection

theorem first_index (r : ℕ) (j : Fin 1) :
    ((generatorIndices r).symm (Sum.inl j)).val=j.val := by rfl

theorem middle_index (r : ℕ) (j : Fin r) :
    ((generatorIndices r).symm (Sum.inr (Sum.inl j))).val=1+j.val := by rfl

theorem last_index (r : ℕ) (j : Fin 1) :
    ((generatorIndices r).symm (Sum.inr (Sum.inr j))).val=1+(r+j.val) := by rfl

theorem word_shift (m : ℕ → ℝ) (base rows n i j : ℕ) :
    NLAPolynomialDegree.readComplex m base ((rows+i)*n+j)=
      NLAPolynomialDegree.readComplex m (base+2*rows*n) (i*n+j) := by
  apply Complex.ext <;> dsimp [NLAPolynomialDegree.readComplex] <;> congr 1 <;> ring

theorem physical_rows (m : ℕ→ℝ) (base r n : ℕ)
    (top : Matrix (Fin 1) (Fin n) ℂ) (mid : Matrix (Fin r) (Fin n) ℂ)
    (bot : Matrix (Fin 1) (Fin n) ℂ)
    (ht : rawMatrix m base 1 n=top)
    (hm : rawMatrix m (base+2*n) r n=mid)
    (hb : rawMatrix m (base+2*n+2*r*n) 1 n=bot) :
    rawMatrix m base (r+2) n=
      (Matrix.fromRows top (Matrix.fromRows mid bot)).submatrix (generatorIndices r) id := by
  apply Matrix.ext
  intro i j
  obtain ⟨k,rfl⟩:=(generatorIndices r).symm.surjective i
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq]
  rcases k with a|b
  · change NLAPolynomialDegree.readComplex m base (((generatorIndices r).symm (Sum.inl a)).val*n+j.val)=top a j
    rw [first_index]
    exact congrFun (congrFun ht a) j
  · rcases b with a|a
    · change NLAPolynomialDegree.readComplex m base (((generatorIndices r).symm (Sum.inr (Sum.inl a))).val*n+j.val)=mid a j
      rw [middle_index,word_shift]
      simpa only [rawMatrix,Nat.mul_one] using congrFun (congrFun hm a) j
    · change NLAPolynomialDegree.readComplex m base (((generatorIndices r).symm (Sum.inr (Sum.inr a))).val*n+j.val)=bot a j
      rw [last_index,word_shift,word_shift]
      simpa only [rawMatrix,Nat.mul_one] using congrFun (congrFun hb a) j

theorem physical_left {n r : ℕ} (m : ℕ→ℝ) (base : ℕ) (L Y : CMatrix n)
    (Q : Matrix (Fin n) (Fin r) ℂ)
    (ht : rawMatrix m base 1 n=(onesColumn n).transpose)
    (hm : rawMatrix m (base+2*n) r n=(L*(-Q)).transpose)
    (hb : rawMatrix m (base+2*n+2*r*n) 1 n=(L*Y*onesColumn n).transpose) :
    (rawMatrix m base (r+2) n).transpose=auxiliaryLeft L Y Q := by
  rw [physical_rows _ _ _ _ _ _ _ ht hm hb]
  apply Matrix.ext
  intro i j
  obtain ⟨k,rfl⟩:=(generatorIndices r).symm.surjective j
  rcases k with a|b
  · simp only [auxiliaryLeft,Matrix.transpose_apply,Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq];rfl
  · rcases b with a|a <;> simp only [auxiliaryLeft,Matrix.transpose_apply,Matrix.submatrix_apply,Equiv.apply_symm_apply,id_eq] <;> rfl

end NLARootGeneralGenerator
end
