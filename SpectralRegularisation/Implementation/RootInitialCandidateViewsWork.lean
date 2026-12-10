module

public import SpectralRegularisation.Implementation.RootInitialCandidateAlgebraWork
public import SpectralRegularisation.Implementation.RootInitialCandidateFramesWork

@[expose] public section

/-! The actual cofactor result supplies scalar cofactors and all original
source views. Its adjoint output is used explicitly; no adjoint or
nonzero-cofactor table is assumed as an input to the fixed candidate code. -/
noncomputable section
set_option autoImplicit false
namespace NLARootInitialCandidateViews
open Matrix DeterministicSpectralRegularisation NLARootInitialCandidateMarshal
  NLALocalIterationCandidateData NLAFFTClientStoredCandidatePrefix
  NLAFFTClientStoredCandidateMatrixPrefix NLAFFTClientCauchyDenseCanonicalData
  NLARootInitialReferenceController NLARootLiteralInitialRoots NLAResolventTrueVectors
  NLARootInitialCandidateAlgebra NLARootInitialCandidateFrames
  NLAFFTClientResolventCofactorPairGeometry

theorem scalar_cofactor_words (n lambda Q F S z B tr : ℕ) (initial cofactors : MachineState)
    (h : NLAFFTClientResolventCofactorPairRoot.Output 32 n 1 1 lambda Q F S z n B tr initial cofactors)
    (j : Fin n) :
    NLAPolynomialDegree.readComplex cofactors.memory (rightBase 32 n 1 1 n S B) j.val=1 ∧
      NLAPolynomialDegree.readComplex cofactors.memory (leftBase 32 n 1 1 n S B) j.val=1 := by
  constructor
  · simpa [NLAFFTClientResolventQueryCofactorMeaning.selectedIndex] using
      selected_vectors_rank_one true n 1 n z lambda F B Q j.val
        (rightBase 32 n 1 1 n S B) cofactors.memory cofactors.memory
        (h.rightVectors j.val j.isLt) (0:Fin 1)
  · simpa [NLAFFTClientResolventQueryCofactorMeaning.selectedIndex] using
      selected_vectors_rank_one false n 1 n z lambda Q F B j.val
        (leftBase 32 n 1 1 n S B) cofactors.memory cofactors.memory
        (h.leftVectors j.val j.isLt) (0:Fin 1)

theorem cofactor_source_views {n : ℕ} (s cofactors : MachineState) (D : SourceData n 1 1)
    (hWords : SourceWords n s D) (hSpans : Spans n s) (tr : ℕ)
    (h : NLAFFTClientResolventCofactorPairRoot.Output 32 n 1 1
      (s.indices 15) (s.indices 17) (s.indices 16) (s.indices 17) (s.indices 96081) n
      (s.indices 31) tr (cofactorState {published s with pc:=0}) cofactors) :
    (fun i : Fin n=>NLAPolynomialDegree.readComplex cofactors.memory (s.indices 15) i.val)=D.eigenvals ∧
      (fun i : Fin n=>NLAPolynomialDegree.readComplex cofactors.memory (s.indices 96081) i.val)=
        (fun i : Fin n=>NLAPolynomialDegree.readComplex s.memory (s.indices 96081) i.val) ∧
      rawMatrix cofactors.memory (s.indices 17) n 1=D.Q ∧
      rawMatrix cofactors.memory (s.indices 19) n n=D.X₀ ∧
      rawMatrix cofactors.memory (s.indices 20) n n=D.W₀ ∧
      rawMatrix cofactors.memory (s.indices 31) 1 n=D.Sᴴ := by
  obtain ⟨hLambda,hX,hW,hQ,hS⟩:=raw_source_views s D hWords
  rcases hSpans with ⟨hl,hf,hq,hx,hw,hb,hz⟩
  have hp:=cofactor_source_prefix n (s.indices 15) (s.indices 17) (s.indices 16)
    (s.indices 17) (s.indices 96081) (s.indices 31) tr s cofactors h
  have hm : (cofactorState {published s with pc:=0}).memory=s.memory :=
    (cofactor_state_memory _).trans (published_memory s)
  refine ⟨(nodeVector_prefix _ _ _ s cofactors hp hl).trans hLambda,
    nodeVector_prefix _ _ _ s cofactors hp (le_of_eq hz),
    (rawMatrix_prefix _ _ _ _ s cofactors hp (by simpa only [Nat.mul_one] using hq)).trans hQ,
    (rawMatrix_prefix _ _ _ _ s cofactors hp (by simpa only [Nat.mul_assoc] using hx)).trans hX,
    (rawMatrix_prefix _ _ _ _ s cofactors hp (by simpa only [Nat.mul_assoc] using hw)).trans hW,?_⟩
  calc
    rawMatrix cofactors.memory (s.indices 31) 1 n =
        NLARectangularCropRoot.readRect cofactors.memory (s.indices 31) 1 n := raw_readRect _ _ _ _
    _ = (NLARectangularCropRoot.readRect (cofactorState {published s with pc:=0}).memory
        (s.indices 17) n 1)ᴴ := h.adjoint
    _ = (rawMatrix s.memory (s.indices 17) n 1)ᴴ := by rw [hm,←raw_readRect]
    _ = D.Sᴴ := congrArg Matrix.conjTranspose hS

end NLARootInitialCandidateViews
end
