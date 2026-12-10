module

public import SpectralRegularisation.Implementation.RootInitialCandidateWordsWork

@[expose] public section

/-! Division guards and positive squared values derived from the actual
candidate arrays and already produced source/root accuracy. Pairing is
the ordinary left-row/right-column product, with no extra conjugation.
These consumers will be appended to the actual literal endpoint. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateGuards
open Matrix DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLALocalIterationCandidateData NLARootInitialReferenceController
  NLARootLiteralInitialRoots NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLARootInitialCandidateWords NLARootInitialCandidateNonzero
open scoped BigOperators

theorem result_pairing_nonzero {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s final : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) (hSpans : Spans n s)
    (hAccuracy : ∀ j : Fin n,
      ‖NLAPolynomialDegree.readComplex s.memory (s.indices 96081) j.val-D.μ j‖ ≤ D.H⁻¹^(60*n))
    (h : Result scheme n 1 1 (s.indices 15) (s.indices 17) (s.indices 16) (s.indices 17)
      (s.indices 96081) (s.indices 19) (s.indices 20) (s.indices 31)
      {published s with pc:=0} final) :
    ∀ j : Fin n,(∑ i : Fin n,
      NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val)*
      NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))≠0 := by
  obtain ⟨hRight,hLeft⟩:=result_words scheme s final D hWords hSpans h
  intro j
  have hNonzero:=(nonzero_at_query D j
    (NLAPolynomialDegree.readComplex s.memory (s.indices 96081) j.val) (hAccuracy j)).2.2
  have hValue : (∑ i : Fin n,
      NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val)*
      NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))=
      sourcePairing D (NLAPolynomialDegree.readComplex s.memory (s.indices 96081) j.val) 0 0 := by
    unfold sourcePairing
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [hLeft j i,hRight i j]
  rw [hValue]
  exact hNonzero

theorem result_vectors_nonzero {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s final : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) (hSpans : Spans n s)
    (hAccuracy : ∀ j : Fin n,
      ‖NLAPolynomialDegree.readComplex s.memory (s.indices 96081) j.val-D.μ j‖ ≤ D.H⁻¹^(60*n))
    (h : Result scheme n 1 1 (s.indices 15) (s.indices 17) (s.indices 16) (s.indices 17)
      (s.indices 96081) (s.indices 19) (s.indices 20) (s.indices 31)
      {published s with pc:=0} final) :
    ∀ j : Fin n,
      (fun i : Fin n=>NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))≠0 ∧
      (fun i : Fin n=>NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val))≠0 := by
  intro j
  have hp:=result_pairing_nonzero scheme s final D hWords hSpans hAccuracy h j
  constructor
  · intro hz
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    have hi:=congrFun hz i
    simp only [hi,Pi.zero_apply,mul_zero]
  · intro hz
    apply hp
    apply Finset.sum_eq_zero
    intro i _
    have hi:=congrFun hz i
    simp only [hi,Pi.zero_apply,zero_mul]

theorem sum_normSq_positive {n : ℕ} (v : Fin n→ℂ) (h : v≠0) :
    0 < ∑ i,Complex.normSq (v i) := by
  classical
  have hex : ∃ i,v i≠0 := by
    by_contra hnot
    apply h
    funext i
    by_contra hi
    exact hnot ⟨i,hi⟩
  obtain ⟨i,hi⟩:=hex
  exact Finset.sum_pos' (fun j _=>Complex.normSq_nonneg _) ⟨i,Finset.mem_univ i,Complex.normSq_pos.mpr hi⟩

theorem result_positive_squares {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s final : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) (hSpans : Spans n s)
    (hAccuracy : ∀ j : Fin n,
      ‖NLAPolynomialDegree.readComplex s.memory (s.indices 96081) j.val-D.μ j‖ ≤ D.H⁻¹^(60*n))
    (h : Result scheme n 1 1 (s.indices 15) (s.indices 17) (s.indices 16) (s.indices 17)
      (s.indices 96081) (s.indices 19) (s.indices 20) (s.indices 31)
      {published s with pc:=0} final) :
    ∀ j : Fin n,
      0 < (∑ i : Fin n,Complex.normSq
        (NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))) ∧
      0 < (∑ i : Fin n,Complex.normSq
        (NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val))) ∧
      0 < Complex.normSq (∑ i : Fin n,
        NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val)*
        NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val)) := by
  intro j
  obtain ⟨hR,hL⟩:=result_vectors_nonzero scheme s final D hWords hSpans hAccuracy h j
  have hp:=result_pairing_nonzero scheme s final D hWords hSpans hAccuracy h j
  exact ⟨sum_normSq_positive _ hR,sum_normSq_positive _ hL,Complex.normSq_pos.mpr hp⟩

end NLARootInitialCandidateGuards
end
