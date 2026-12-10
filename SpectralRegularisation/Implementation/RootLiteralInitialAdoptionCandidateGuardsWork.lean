module

public import SpectralRegularisation.Implementation.RootLiteralInitialAdoptionCandidatesWork
public import SpectralRegularisation.Implementation.RootInitialCandidateGuardsWork

@[expose] public section

/-! Append actual physical vector meanings and derived division guards
to the stronger-precision literal candidate program and all its original data,
history, domain, error and clock conclusions. No new instruction or
execution credit; this remains a batch-reference auxiliary, with exact
basis adoption and the original first-selection controller separate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralInitialAdoptionCandidateGuards
open DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLARootLiteralInitialRoots NLARootLiteralInitialReference
  NLARootInitialReferenceController NLAResolventTrueVectors
  NLARootLiteralInitialAdoptionCandidates NLARootLocalStagePotential
open scoped BigOperators Matrix.Norms.L2Operator

theorem exists_verified_literal_initial_adoption_candidates_with_guards {q R : ℕ}
    (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2  ≤  q) :
    ∃ (code : Program) (K : ℝ),0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2  ≤  n → 0<delta → delta<1/2 → ‖A‖  ≤  1 →
        ∃ (a b c : ℕ) (reference roots final : MachineState) (D : SourceData n 1 1) (p : Parameters),
          execute code ((a+1+(b+1+0))+1+(c+1+0)) (initialState n A delta)=some final ∧ Halted code final ∧
          InitialHistory n q R A delta reference ∧ SourceWords n roots D ∧ Spans n roots ∧
          NLARootInitialParameters.Words n delta roots p ∧ NLARootInitialParameters.Largest p ∧ D.H=H p ∧
          (∀ i : Fin n,‖D.μ i‖ ≤ 2) ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val-D.μ i‖
             ≤ eta p*(D.H⁻¹)^(100*n)) ∧
          roots.indices 4500=2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L ∧
          NLALocalIterationCandidateData.Result scheme n 1 1 (roots.indices 15) (roots.indices 17)
            (roots.indices 16) (roots.indices 17) (roots.indices 96081) (roots.indices 19) (roots.indices 20)
            (roots.indices 31) {published roots with pc:=0} final ∧
          NLAMatrixMemoryRefinement.readMatrix final.memory (final.indices 115021) n=D.B ∧
          (∀ d i,(d,i) ∈ cacheMap → final.indices d=roots.indices i) ∧
          (∀ i : Fin n,‖NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val-D.μ i‖
             ≤  D.H⁻¹^(60*n)) ∧
          (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val
             ≠  D.eigenvals j) ∧
          ‖D.B-A‖ < delta/3 ∧
          8*NLARootOldPoleReferenceDistance.paperG0 n delta  ≤  ‖D.B.charpoly.discr‖ ∧
          (a:ℝ)  ≤  K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 ∧
          (b:ℝ)  ≤  NLARootAdoptionRoot.timeBudget {reference with pc:=0} ∧
          c  ≤  NLALocalIterationCandidateProgram.clock q R n 1 1
            (roots.indices 17) (roots.indices 96081) (roots.indices 31)+26 ∧
          (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val)=
            NLAResolventVectorAccuracy.sourceRight D
              (NLAPolynomialDegree.readComplex final.memory (final.indices 115022) j.val) 0 i 0) ∧
          (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 16) (i.val*n+j.val)=
            NLAResolventVectorAccuracy.sourceLeft D
              (NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val) 0 0 j) ∧
          (∀ j : Fin n,(∑ i : Fin n,
            NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val)*
            NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))≠0) ∧
          (∀ j : Fin n,
            0 < (∑ i : Fin n,Complex.normSq
              (NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))) ∧
            0 < (∑ i : Fin n,Complex.normSq
              (NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val))) ∧
            0 < Complex.normSq (∑ i : Fin n,
              NLAPolynomialDegree.readComplex final.memory (final.indices 16) (j.val*n+i.val)*
              NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val))) := by
  obtain ⟨code,K,hK,hInitial⟩:=exists_verified_literal_initial_adoption_candidates scheme hq
  refine ⟨code,K,hK,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,b,c,reference,roots,final,D,p,he,hh,hHistory,hWords,hSpans,hParameters,hLargest,
    hOriginalH,hNorm,hStrong,hBits,hResult,hB,hCache,
    hAccuracy,hAway,hError,hDiscr,hInitClock,hRootClock,hCandidateClock⟩:=
    hInitial n A delta hn hd hHalf hA
  have hPrefix : ∀ x : ℕ,x<roots.indices 31 → final.memory x=roots.memory x := by
    intro x hx
    exact (hResult.memory_prefix x hx).trans (congrFun (published_memory roots) x)
  have hQuery (i : Fin n) :
      NLAPolynomialDegree.readComplex final.memory (final.indices 115022) i.val=
        NLAPolynomialDegree.readComplex roots.memory (roots.indices 96081) i.val := by
    rw [hCache 115022 96081 (by simp [cacheMap])]
    exact query_words_prefix roots.memory final.memory (roots.indices 96081) (roots.indices 31)
      (le_of_eq hSpans.2.2.2.2.2.2) hPrefix i
  have hRootAccuracy : ∀ j : Fin n,
      ‖NLAPolynomialDegree.readComplex roots.memory (roots.indices 96081) j.val-D.μ j‖ ≤ D.H⁻¹^(60*n) := by
    intro j
    rw [←hQuery j]
    exact hAccuracy j
  obtain ⟨hRight,hLeft⟩:=NLARootInitialCandidateWords.result_words scheme roots final D hWords hSpans hResult
  have hPair:=NLARootInitialCandidateGuards.result_pairing_nonzero scheme roots final D
    hWords hSpans hRootAccuracy hResult
  have hPositive:=NLARootInitialCandidateGuards.result_positive_squares scheme roots final D
    hWords hSpans hRootAccuracy hResult
  refine ⟨a,b,c,reference,roots,final,D,p,he,hh,hHistory,hWords,hSpans,hParameters,hLargest,
    hOriginalH,hNorm,hStrong,hBits,hResult,hB,hCache,
    hAccuracy,hAway,hError,hDiscr,hInitClock,hRootClock,hCandidateClock,?_,?_,hPair,hPositive⟩
  · intro i j
    rw [hQuery j]
    exact hRight i j
  · intro i j
    rw [hQuery i]
    exact hLeft i j

end NLARootLiteralInitialAdoptionCandidateGuards
end
