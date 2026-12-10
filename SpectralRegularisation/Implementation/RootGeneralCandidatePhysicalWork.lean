module

public import SpectralRegularisation.Implementation.RootGeneralCandidatePairWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateEntriesWork

@[expose] public section

/-! Every index below is bound to one paired cofactor execution. The same
selected column and row determine the two stored source vectors. The old
source matrix, query table and reference eigenbasis are read through their
proved memory frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAccuracy
  NLAResolventVectorAlgebra NLAFFTClientResolventStoredSourceData
  NLAFFTClientCauchyDenseCanonicalData NLAFFTClientResolventCofactorPairGeometry
  NLAFFTClientStoredCandidateMatrixPrefix NLAFFTClientStoredCandidatePrefix

theorem physical_selection {q R n r s lambda Q F S query X W B : ℕ} {scheme : NLAFixedRankMatrix.Scheme q R}
    (D : SourceData n r s) {initial final : MachineState} (stored : Stored D lambda Q F S X W initial)
    (live : Live n r s lambda Q F S query X W B)
    (h : NLALocalIterationCandidateData.Result scheme n r s lambda Q F S query X W B initial final) :
    ∃ pick : Selected D (vectorWords n initial.memory query),
      (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 15) (i.val*n+j.val)=
        sourceRight D (vectorWords n initial.memory query j) (pick.rc j) i 0) ∧
      (∀ i j : Fin n,NLAPolynomialDegree.readComplex final.memory (final.indices 16) (i.val*n+j.val)=
        sourceLeft D (vectorWords n initial.memory query i) (pick.lr i) 0 j) ∧
      (∀ k j,rawMatrix final.memory (final.indices 113711) r n k j=
        (rightSmall D.eigenvals (vectorWords n initial.memory query j) D.Q D.F D.S).adjugate k (pick.rc j)) ∧
      (∀ j k,rawMatrix final.memory (final.indices 113712) n s j k=
        (leftSmall D.eigenvals (vectorWords n initial.memory query j) D.Q D.F D.S).adjugate (pick.lr j) k) ∧
      final.indices 113711+2*r*n ≤ final.indices 31 ∧ final.indices 113712+2*n*s ≤ final.indices 31 := by
  rcases h.stages with ⟨tc,c,hC,tv,v,hV,hm,hp⟩
  have h0:=NLARootInitialCandidateFrames.cofactor_state_memory initial
  obtain ⟨hw,hz,hX,hW⟩:=source_views D (source_state_memory stored h0) live hC
  rw [h0] at hz
  have selected:=pair_selection D hw hC
  rw [hz] at selected
  obtain ⟨pick,hr,hl⟩:=selected
  let C:=rawMatrix c.memory (rightBase 32 n r s n S B) r n
  let U:=rawMatrix c.memory (leftBase 32 n r s n S B) n s
  have nodes : (fun i : Fin n=>NLAPolynomialDegree.readComplex c.memory lambda i.val)=D.eigenvals:=hw.eigenvalues
  have queries : (fun i : Fin n=>NLAPolynomialDegree.readComplex c.memory query i.val)=vectorWords n initial.memory query:=hz
  have hQ : rawMatrix c.memory Q n r=D.Q:=hw.rightFactor
  have hSH : rawMatrix c.memory B s n=D.Sᴴ:=hw.leftFactor
  have gR : rightBase 32 n r s n S B+2*r*n ≤ NLALocalIterationCandidateProgram.cofactorEnd n r s S B := by
    rw [NLAFFTClientResolventCofactorPairWordFrames.right_payload_end]
    exact rightEnd_le_finalEnd 32 n r s n S B
  have gL : leftBase 32 n r s n S B+2*n*s ≤ NLALocalIterationCandidateProgram.cofactorEnd n r s S B :=
    NLAFFTClientResolventCofactorPairWordFrames.left_payload_before_end 32 n r s n S B
  have gF:= (NLAFFTClientStoredCandidateGeometry.persistent_bounds n r s
    (NLALocalIterationCandidateProgram.cofactorEnd n r s S B)).2.2.2.2.2.2
  refine ⟨pick,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    have w:=hV.rightWords i j
    rw [NLARootInitialCandidateFrames.vector_state_memory,nodes,queries,hQ,hX] at w
    rw [h.right_pointer,hm]
    exact w.trans (right_entry D _ C pick.rc hr i j)
  · intro i j
    have w:=hV.leftWords i j
    rw [NLARootInitialCandidateFrames.vector_state_memory,nodes,queries,hSH,hW] at w
    rw [h.left_pointer,hm]
    exact w.trans (left_entry D _ U pick.lr hl i j)
  · rw [h.right_cofactor_pointer,rawMatrix_prefix _ _ _ _ c final hp gR]
    exact hr
  · rw [h.left_cofactor_pointer,rawMatrix_prefix _ _ _ _ c final hp gL]
    exact hl
  · rw [h.right_cofactor_pointer,h.frontier]
    exact gR.trans gF
  · rw [h.left_cofactor_pointer,h.frontier]
    exact gL.trans gF

end NLARootGeneralCandidate
end
