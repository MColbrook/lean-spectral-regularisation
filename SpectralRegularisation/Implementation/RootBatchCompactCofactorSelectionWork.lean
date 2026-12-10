module

public import SpectralRegularisation.Implementation.RootGeneralCandidatePairWork

@[expose] public section

/-! The selected cofactors for m actual query nodes in the current n by n source.
The two contracts are read directly from the arbitrary-query pair program.
The proof of selection reuses NLARootGeneralCandidate.pair_selection with
the query count independent of n; the original target-word conventions remain. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAlgebra
  NLASelectedCofactorBatchMeaning NLAFFTClientResolventStoredSourceData
  NLAFFTClientResolventStoredSourceSmall NLAFFTClientResolventQueryCofactorMeaning
  NLAFFTClientResolventCofactorPairGeometry NLAFFTClientCauchyDenseCanonicalData NLARootGeneralCandidate

structure CompactSelection {n m r s : ℕ} (D : SourceData n r s) (nodes : Fin m→ℂ) where
  rr : Fin m→Fin r
  rc : Fin m→Fin r
  lr : Fin m→Fin s
  lc : Fin m→Fin s
  rightMax : ∀ j,maximal (rightSmall D.eigenvals (nodes j) D.Q D.F D.S).adjugate (rr j) (rc j)
  leftMax : ∀ j,maximal (leftSmall D.eigenvals (nodes j) D.Q D.F D.S).adjugate (lr j) (lc j)

theorem compact_pair_selection {n m r s lambda Q F S z B ticks : ℕ} (D : SourceData n r s)
    {initial final : MachineState} (hWords : SourceWords D lambda Q F B final.memory)
    (stage : NLAFFTClientResolventCofactorPairRoot.Output 32 n r s lambda Q F S z m B ticks initial final) :
    ∃ pick : CompactSelection D (vectorWords m final.memory z),
      (∀ i j,rawMatrix final.memory (rightBase 32 n r s m S B) r m i j=
        (rightSmall D.eigenvals (vectorWords m final.memory z j) D.Q D.F D.S).adjugate i (pick.rc j)) ∧
      (∀ j i,rawMatrix final.memory (leftBase 32 n r s m S B) m s j i=
        (leftSmall D.eigenvals (vectorWords m final.memory z j) D.Q D.F D.S).adjugate (pick.lr j) i) := by
  classical
  let queries:=vectorWords m final.memory z
  have ranks:=NLAResolventSourceRankPositive.ranks_positive D
  have hr (j : Fin m) : ∃ row col : Fin r,
      maximal (rightSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate row col ∧
      ∀ i,rawMatrix final.memory (rightBase 32 n r s m S B) r m i j=
        (rightSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate i col := by
    obtain ⟨row,col,hmax,_,hw⟩:=stage.rightVectors j.val j.isLt ranks.1
    rw [rightSmall_eq D lambda Q F B z j.val final.memory hWords] at hmax hw
    refine ⟨row,col,hmax,?_⟩
    intro i
    simpa only [rawMatrix,selectedIndex,selectedValue,queries,vectorWords,↓reduceIte] using hw i
  have hl (j : Fin m) : ∃ row col : Fin s,
      maximal (leftSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate row col ∧
      ∀ i,rawMatrix final.memory (leftBase 32 n r s m S B) m s j i=
        (leftSmall D.eigenvals (queries j) D.Q D.F D.S).adjugate row i := by
    obtain ⟨row,col,hmax,_,hw⟩:=stage.leftVectors j.val j.isLt ranks.2
    rw [leftSmall_eq D lambda Q F B z j.val final.memory hWords] at hmax hw
    refine ⟨row,col,hmax,?_⟩
    intro i
    simpa only [rawMatrix,selectedIndex,selectedValue,queries,vectorWords,Bool.false_eq_true,↓reduceIte] using hw i
  choose rr rc hrm hrw using hr
  choose lr lc hlm hlw using hl
  exact ⟨⟨rr,rc,lr,lc,hrm,hlm⟩,fun i j=>hrw j i,hlw⟩


end NLARootBatch
end
