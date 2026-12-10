module

public import SpectralRegularisation.Implementation.RootInitialCandidateViewsWork

@[expose] public section

/-! Identify both actual output arrays with the manuscript's rank-one
resolvent column/ordinary row at every computed query. Source data and
stage witnesses here are intermediate results already produced by the
fixed literal caller, not additional Main inputs. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateWords
open Matrix DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLALocalIterationCandidateData NLALocalIterationCandidateProgram
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientStoredCandidateAlgebra
  NLARootInitialReferenceController NLARootLiteralInitialRoots NLAResolventTrueVectors
  NLAResolventVectorAccuracy NLARootInitialCandidateAlgebra
  NLARootInitialCandidateFrames NLARootInitialCandidateViews
  NLAFFTClientResolventCofactorPairGeometry

theorem result_words {n q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (s final : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) (hSpans : Spans n s)
    (h : Result scheme n 1 1 (s.indices 15) (s.indices 17) (s.indices 16) (s.indices 17)
      (s.indices 96081) (s.indices 19) (s.indices 20) (s.indices 31)
      {published s with pc:=0} final) :
    (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val)=
      sourceRight D (NLAPolynomialDegree.readComplex s.memory (s.indices 96081) j.val) 0 i 0) ∧
    (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 16) (i.val*n+j.val)=
      sourceLeft D (NLAPolynomialDegree.readComplex s.memory (s.indices 96081) i.val) 0 0 j) := by
  rcases h.stages with ⟨tc,cofactors,hC,tv,vectors,hV,hFinal,hPrefix⟩
  obtain ⟨hl,hz,hq,hx,hw,hsh⟩:=cofactor_source_views s cofactors D hWords hSpans tc hC
  have hCunit : ∀ j : Fin n,
      rawMatrix cofactors.memory (rightBase 32 n 1 1 n (s.indices 17) (s.indices 31)) 1 n 0 j=1 := by
    intro j
    simpa only [rawMatrix,Fin.val_zero,zero_mul,zero_add] using
      (scalar_cofactor_words _ _ _ _ _ _ _ _ _ _ hC j).1
  have hLunit : ∀ i : Fin n,
      rawMatrix cofactors.memory (leftBase 32 n 1 1 n (s.indices 17) (s.indices 31)) n 1 i 0=1 := by
    intro i
    simpa only [rawMatrix,Fin.val_zero,Nat.mul_one,Nat.add_zero] using
      (scalar_cofactor_words _ _ _ _ _ _ _ _ _ _ hC i).2
  constructor
  · intro i j
    have hRight:=hV.rightWords i j
    rw [vector_state_memory,hl,hz,hq,hx] at hRight
    calc
      NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val) =
          NLAPolynomialDegree.readComplex vectors.memory
            (NLAFFTClientStoredCandidateGeometry.rightOutput n 1 1
              (cofactorEnd n 1 1 (s.indices 17) (s.indices 31))) (i.val*n+j.val) := by
        rw [h.right_pointer,hFinal]
      _ = _ := hRight
      _ = _ := right_candidate_source D _ _ hCunit i j
  · intro i j
    have hLeft:=hV.leftWords i j
    rw [vector_state_memory,hl,hz,hsh,hw] at hLeft
    calc
      NLAPolynomialDegree.readComplex final.memory (final.indices 16) (i.val*n+j.val) =
          NLAPolynomialDegree.readComplex vectors.memory
            (NLAFFTClientStoredCandidateGeometry.leftOutput n 1 1
              (cofactorEnd n 1 1 (s.indices 17) (s.indices 31))) (i.val*n+j.val) := by
        rw [h.left_pointer,hFinal]
      _ = _ := hLeft
      _ = _ := left_candidate_source D _ _ hLunit i j

end NLARootInitialCandidateWords
end
