module

public import SpectralRegularisation.Implementation.RootBatchCofactorPairToAbsoluteSourcesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace NLARootBatch.Pairing
open Matrix DeterministicSpectralRegularisation NLAResolventTrueVectors NLAResolventVectorAlgebra NLARootGeneralCandidate NLASelectedCofactorBatchMeaning
  NLAFFTClientResolventStoredSourceData NLAFFTClientResolventStoredSourceSmall NLAFFTClientResolventQueryCofactorMeaning
  NLAFFTClientResolventQueryCofactorGeometry NLAFFTClientCauchyDenseCanonicalData
/-- The same witnesses as pair_selection, now read directly from each separate executed fast query. -/
theorem true_right_cofactor_call {n r l lambda Q F SH z B ticks:ℕ} (D:SourceData n r l)
    {a f:MachineState} (data:SourceWords D lambda Q F SH a.memory)
    (stage:NLAFFTClientResolventQueryCofactorRoot.Output true 32 n r l n z lambda F SH Q B ticks a f):
    ∃ rr rc:Fin n→Fin r,
      (∀ i,maximal (rightSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate (rr i) (rc i)) ∧
      ∀ (k:Fin r) (i:Fin n),rawMatrix f.memory (vectorBase true 32 n r n B) r n k i=
        (rightSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate k (rc i):=by
  classical
  have each (i:Fin n):∃ rr rc:Fin r,maximal (rightSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate rr rc ∧
      ∀ k:Fin r,rawMatrix f.memory (vectorBase true 32 n r n B) r n k i=
      (rightSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate k rc:=by
    obtain ⟨row,col,hmax,_,hw⟩:=stage.selected i.val i.isLt (NLAResolventSourceRankPositive.ranks_positive D).1
    rw [rightSmall_eq D lambda Q F SH z i.val a.memory data] at hmax hw
    exact ⟨row,col,hmax,fun k=>by simpa only [rawMatrix,selectedIndex,selectedValue,vectorWords,↓reduceIte] using hw k⟩
  choose rr rc hm hw using each
  exact ⟨rr,rc,hm,fun k i=>hw i k⟩
theorem true_left_cofactor_call {n r l lambda Q F SH z B ticks:ℕ} (D:SourceData n r l)
    {a f:MachineState} (data:SourceWords D lambda Q F SH a.memory)
    (stage:NLAFFTClientResolventQueryCofactorRoot.Output false 32 n l r n z lambda Q F SH B ticks a f):
    ∃ lr lc:Fin n→Fin l,
      (∀ i,maximal (leftSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate (lr i) (lc i)) ∧
      ∀ (i:Fin n) (k:Fin l),rawMatrix f.memory (vectorBase false 32 n l n B) n l i k=
        (leftSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate (lr i) k:=by
  classical
  have each (i:Fin n):∃ lr lc:Fin l,maximal (leftSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate lr lc ∧
      ∀ k:Fin l,rawMatrix f.memory (vectorBase false 32 n l n B) n l i k=
      (leftSmall D.eigenvals (vectorWords n a.memory z i) D.Q D.F D.S).adjugate lr k:=by
    obtain ⟨row,col,hmax,_,hw⟩:=stage.selected i.val i.isLt (NLAResolventSourceRankPositive.ranks_positive D).2
    rw [leftSmall_eq D lambda Q F SH z i.val a.memory data] at hmax hw
    exact ⟨row,col,hmax,fun k=>by simpa only [rawMatrix,selectedIndex,selectedValue,vectorWords,Bool.false_eq_true,↓reduceIte] using hw k⟩
  choose lr lc hm hw using each
  exact ⟨lr,lc,hm,hw⟩
end NLARootBatch.Pairing
end
