module

public import SpectralRegularisation.Implementation.RootGeneralCandidateSelectedWork
public import SpectralRegularisation.Implementation.RootGeneralCandidateViewsWork

@[expose] public section

/-! The choices in the norm and basis proofs are taken from the adjugate
entries actually selected by the cofactor program, for every query. Choice
only names the witnesses already specified by the executed comparisons. -/
noncomputable section
set_option autoImplicit false
namespace NLARootGeneralCandidate
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAlgebra
  NLASelectedCofactorBatchMeaning NLAFFTClientResolventStoredSourceData
  NLAFFTClientResolventStoredSourceSmall NLAFFTClientResolventQueryCofactorMeaning
  NLAFFTClientResolventCofactorPairGeometry NLAFFTClientCauchyDenseCanonicalData

theorem pair_selection {n r s lambda Q F S z B ticks : ℕ} (D : SourceData n r s)
    {initial final : MachineState} (hWords : SourceWords D lambda Q F B final.memory)
    (stage : NLAFFTClientResolventCofactorPairRoot.Output 32 n r s lambda Q F S z n B ticks initial final) :
    ∃ pick : Selected D (vectorWords n final.memory z),
      (∀ i j,rawMatrix final.memory (rightBase 32 n r s n S B) r n i j=
        (rightSmall D.eigenvals (vectorWords n final.memory z j) D.Q D.F D.S).adjugate i (pick.rc j)) ∧
      (∀ j i,rawMatrix final.memory (leftBase 32 n r s n S B) n s j i=
        (leftSmall D.eigenvals (vectorWords n final.memory z j) D.Q D.F D.S).adjugate (pick.lr j) i) := by
  classical
  let queries:=vectorWords n final.memory z
  have ranks:=NLAResolventSourceRankPositive.ranks_positive D
  have hr (j : Fin n) : ∃ row col : Fin r,
      maximal (rightSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate row col ∧
      ∀ i,rawMatrix final.memory (rightBase 32 n r s n S B) r n i j=
        (rightSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate i col := by
    obtain ⟨row,col,hmax,_,hw⟩:=stage.rightVectors j.val j.isLt ranks.1
    rw [rightSmall_eq D lambda Q F B z j.val final.memory hWords] at hmax hw
    refine ⟨row,col,hmax,?_⟩
    intro i
    simpa only [rawMatrix,selectedIndex,selectedValue,queries,vectorWords,↓reduceIte] using hw i
  have hl (j : Fin n) : ∃ row col : Fin s,
      maximal (leftSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate row col ∧
      ∀ i,rawMatrix final.memory (leftBase 32 n r s n S B) n s j i=
        (leftSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate row i := by
    obtain ⟨row,col,hmax,_,hw⟩:=stage.leftVectors j.val j.isLt ranks.2
    rw [leftSmall_eq D lambda Q F B z j.val final.memory hWords] at hmax hw
    refine ⟨row,col,hmax,?_⟩
    intro i
    simpa only [rawMatrix,selectedIndex,selectedValue,queries,vectorWords,Bool.false_eq_true,↓reduceIte] using hw i
  choose rr rc hrm hrw using hr
  choose lr lc hlm hlw using hl
  exact ⟨⟨rr,rc,lr,lc,hrm,hlm⟩,fun i j=>hrw j i,hlw⟩

end NLARootGeneralCandidate
end
