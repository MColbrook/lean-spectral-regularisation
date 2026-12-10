module

public import SpectralRegularisation.Implementation.RootBatchReferenceQuadraticFromTargetWordsWork
public import SpectralRegularisation.Implementation.RootBatchReferencePaddedTargetTermsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
theorem full_slot_surjective {T M s:ℕ}:Function.Surjective (@physicalFeatureIndex T M s M le_rfl):=by
  classical
  apply ((Fintype.bijective_iff_injective_and_card _).mpr ⟨physical_feature_injective le_rfl,?_⟩).surjective
  simp [FeatureIndex,Offset,localMomentWidth,Fintype.card_sum,Fintype.card_prod,Nat.mul_assoc,Nat.add_comm]
theorem observed_coefficient_weights {k τ r M s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)(le:r≤M)
    (mem:ℕ→ℝ)(out:ℕ):
    let T:=τ+14
    let v:=localMomentWidth T M s
    let w:=tailBankWeights (v:=v) mem out
    (∀h:Fin (T+1),∀o:Offset 20,∀ a:Fin M,∀ e:Fin s,
      w (physicalFeatureIndex le_rfl (Sum.inr (h,o,a,e):FeatureIndex T M s))=paddedCoefficient x c z T h.val
      (offsetCell 20 (sourceKey (cellWidth h.val) z) o) a.val e.val) →
    (NLAPolynomialDegree.readComplex mem out ((T+1)*1681*(M*s))=
      ∑j∈unresolvedIndices x z T,lowCoordinate x U c z j) →
    (∀j:FeatureIndex T r s,w (physicalFeatureIndex le j)=featureWeight x U c z j) ∧
    ∀i:Fin v,(∀j:FeatureIndex T r s,i≠physicalFeatureIndex le j) → w i=0:=by
  classical
  intro T v w actual near
  constructor
  · rintro (u|⟨h,o,a,e⟩)
    · exact near
    · let a0:Fin M:=⟨a.val,a.isLt.trans_le le⟩
      have word:=actual h o a0 e
      have fit:a0.val<r:=a.isLt
      apply Eq.trans (show w (physicalFeatureIndex le (.inr (h,o,a,e)))=w (physicalFeatureIndex le_rfl (.inr (h,o,a0,e))) from rfl)
      apply Eq.trans word
      unfold paddedCoefficient
      rw [dif_pos fit]
      rfl
  · intro i outside
    obtain ⟨f,hf⟩:=full_slot_surjective i
    rcases f with u|⟨h,o,a,e⟩
    · exact False.elim (outside (Sum.inl ()) (hf.symm))
    · by_cases live:a.val<r
      · let j:FeatureIndex T r s:=.inr (h,o,⟨a.val,live⟩,e)
        exact False.elim (outside j (hf.symm))
      · rw [←hf,actual]
        exact dif_neg live
end NLARootBatch.MomentGeometry
end
