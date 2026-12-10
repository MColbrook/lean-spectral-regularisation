module

public import SpectralRegularisation.Implementation.IdentityPaddingDiagonalWork
public import SpectralRegularisation.Implementation.MatrixPaddingMemoryWork
public import SpectralRegularisation.Implementation.MatrixConjugateTransposeWork
public import SpectralRegularisation.Implementation.FastGramInverseAlgebraWork

@[expose] public section

noncomputable section
namespace NLAIdentityPaddingRefinement
open Matrix DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open NLAFixedRankMatrixRecursion NLAMatrixPaddingMemory NLAIdentityPaddingDiagonal
open scoped ComplexConjugate

def paddedIdentity (n N : ℕ) (h : n ≤ N) (A : CMatrix n) : CMatrix N :=
  (Matrix.fromBlocks A 0 0 (1 : CMatrix (N-n))).submatrix
    (paddingEquiv n N h).symm (paddingEquiv n N h).symm

theorem paddedIdentity_isUnit (n N : ℕ) (h : n ≤ N) (A : CMatrix n) (hA : IsUnit A) :
    IsUnit (paddedIdentity n N h A) := by
  let e : Fin (n+(N-n)) ≃ Fin N := finCongr (Nat.add_sub_of_le h)
  have hEq : paddedIdentity n N h A =
      (NLAFastGramInverseAlgebra.identityPad n (N-n) A).submatrix e.symm e.symm := by
    ext i j
    simp [paddedIdentity,NLAFastGramInverseAlgebra.identityPad,NLAPositiveGramSchur.mergeMatrix,
      paddingEquiv,e,Matrix.submatrix]
  rw [hEq]
  exact (Matrix.isUnit_submatrix_equiv e.symm e.symm).mpr
    (NLAFastGramInverseAlgebra.identityPad_isUnit n (N-n) A hA)

theorem imag_frame (n N base : ℕ) (old new : ℕ → ℝ)
    (hFrame : ∀ a, (∀ i, n ≤ i → i < N → a ≠ diagonalAddress base N i) → new a = old a)
    (r c : ℕ) : new (base+2*(N*r+c)+1) = old (base+2*(N*r+c)+1) := by
  apply hFrame
  intro i hi hN
  have hAddr : diagonalAddress base N i = base+2*((N+1)*i) := by unfold diagonalAddress;ring
  rw [hAddr]
  omega

theorem real_frame (n N base r c : ℕ) (old new : ℕ → ℝ) (hr : r < N) (hc : c < N)
    (hNot : ¬(n ≤ r ∧ r = c))
    (hFrame : ∀ a, (∀ i, n ≤ i → i < N → a ≠ diagonalAddress base N i) → new a = old a) :
    new (base+2*(N*r+c)) = old (base+2*(N*r+c)) := by
  apply hFrame
  intro i hStart hi he
  have hCell : N*r+c = N*i+i := by unfold diagonalAddress at he;nlinarith only [he]
  have hSame := NLAMatrixConjugateTranspose.cell_index_injective N c i r i hc hi hCell
  exact hNot ⟨by omega,by omega⟩

theorem unchanged_cell (n N base : ℕ) (old new : ℕ → ℝ) (r c : Fin N)
    (hNot : ¬(n ≤ r.val ∧ r = c))
    (hFrame : ∀ a, (∀ i, n ≤ i → i < N → a ≠ diagonalAddress base N i) → new a = old a) :
    readMatrix new base N r c = readMatrix old base N r c := by
  apply Complex.ext
  · exact real_frame n N base r.val c.val old new r.isLt c.isLt
      (by intro h;apply hNot;exact ⟨h.1,Fin.ext h.2⟩) hFrame
  · exact imag_frame n N base old new hFrame r.val c.val

theorem completed_matrix (n N base : ℕ) (h : n ≤ N) (A : CMatrix n) (old new : ℕ → ℝ)
    (hOld : readMatrix old base N = zeroPad n N h A)
    (hWords : ∀ i, n ≤ i → i < N → new (diagonalAddress base N i) = 1)
    (hFrame : ∀ a, (∀ i, n ≤ i → i < N → a ≠ diagonalAddress base N i) → new a = old a) :
    readMatrix new base N = paddedIdentity n N h A := by
  ext r c
  obtain ⟨r,rfl⟩ := (paddingEquiv n N h).surjective r
  obtain ⟨c,rfl⟩ := (paddingEquiv n N h).surjective c
  cases r with
  | inl r =>
    have hLow : (paddingEquiv n N h (Sum.inl r)).val < n := by rw [paddingEquiv_inl_value];exact r.isLt
    rw [unchanged_cell n N base old new _ _ (by omega) hFrame,hOld]
    cases c <;> simp [zeroPad,paddedIdentity,Matrix.submatrix]
  | inr r =>
    cases c with
    | inl c =>
      have hDifferent : paddingEquiv n N h (Sum.inr r) ≠ paddingEquiv n N h (Sum.inl c) := by simp
      rw [unchanged_cell n N base old new _ _ (by simp [hDifferent]) hFrame,hOld]
      simp [zeroPad,paddedIdentity,Matrix.submatrix]
    | inr c =>
      by_cases hrc : r = c
      · subst c
        have hRow : n ≤ (paddingEquiv n N h (Sum.inr r)).val := by rw [paddingEquiv_inr_value];omega
        have hOldZero := congrArg (fun M : CMatrix N => M (paddingEquiv n N h (Sum.inr r))
          (paddingEquiv n N h (Sum.inr r))) hOld
        have hImagZero : (readMatrix old base N (paddingEquiv n N h (Sum.inr r))
            (paddingEquiv n N h (Sum.inr r))).im = 0 := by
          simpa [zeroPad,Matrix.submatrix] using congrArg Complex.im hOldZero
        have hOne : readMatrix new base N (paddingEquiv n N h (Sum.inr r))
            (paddingEquiv n N h (Sum.inr r)) = 1 := by
          apply Complex.ext
          · have hw := hWords _ hRow (paddingEquiv n N h (Sum.inr r)).isLt
            change new (base+2*(N*(paddingEquiv n N h (Sum.inr r)).val+
              (paddingEquiv n N h (Sum.inr r)).val)) = 1
            convert hw using 1 <;> unfold diagonalAddress <;> ring
          · change new (base+2*(N*(paddingEquiv n N h (Sum.inr r)).val+
              (paddingEquiv n N h (Sum.inr r)).val)+1) = 0
            rw [imag_frame n N base old new hFrame]
            exact hImagZero
        rw [hOne]
        simp [paddedIdentity,Matrix.submatrix]
      · have hDifferent : paddingEquiv n N h (Sum.inr r) ≠ paddingEquiv n N h (Sum.inr c) := by simpa using hrc
        rw [unchanged_cell n N base old new _ _ (by simp [hDifferent]) hFrame,hOld]
        simp [zeroPad,paddedIdentity,Matrix.submatrix,Matrix.one_apply,hrc]

theorem diagonalProgram_identity (n N base : ℕ) (h : n ≤ N) (A : CMatrix n) (s : MachineState)
    (hpc : s.pc = 0) (hN : s.indices 0 = N) (hn : s.indices 1 = n) (hBase : s.indices 17 = base)
    (hOld : readMatrix s.memory base N = zeroPad n N h A) :
    ∃ t final, execute diagonalProgram t s = some final ∧ Halted diagonalProgram final ∧
      t ≤ 4*(N-n)+10 ∧ readMatrix final.memory base N = paddedIdentity n N h A ∧
      (∀ a, a < base ∨ base+2*(N*N) ≤ a → final.memory a = s.memory a) ∧
      (∀ i, 8 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 1 ≤ i → final.registers i = s.registers i) := by
  obtain ⟨t,final,he,hh,hp,ht,hw,hf,hi,hr⟩ := diagonalProgram_correct N n base h s hpc hN hn hBase
  refine ⟨t,final,he,hh,ht,completed_matrix n N base h A s.memory final.memory hOld hw hf,?_,hi,hr⟩
  intro a ha
  apply hf a
  intro i hStart hi heq
  have hCell := rowMajor_lt N i i hi hi
  unfold diagonalAddress at heq
  rcases ha with hLow|hHigh
  · omega
  · nlinarith only [hCell,heq,hHigh]

end NLAIdentityPaddingRefinement
