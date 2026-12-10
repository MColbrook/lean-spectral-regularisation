module

public import SpectralRegularisation.Implementation.RootBatchReferencePaddedCellIndexWork
public import SpectralRegularisation.Implementation.RootBatchReferenceCellFeaturesWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

abbrev FeatureIndex (T r s:ℕ):=Unit ⊕ (Fin (T+1)×(Offset 20×(Fin r×Fin s)))

def featureVector {d r s τ:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (z:ℂ)
    (f:FeatureIndex (τ+14) r s) (i:Fin d):ℂ:=
  match f with
  | .inl _=>if i∈unresolvedIndices x z (τ+14) then 1 else 0
  | .inr (h,v,a,j)=>
    let I:=offsetCell 20 (sourceKey (cellWidth h.val) z) v
    if I∈acceptedKeys x z (τ+14) h.val then cellFeature x U h.val I a j.val i else 0

def featureWeight {d r s τ:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (z:ℂ)
    (f:FeatureIndex (τ+14) r s):ℂ:=
  match f with
  | .inl _=>∑ i∈unresolvedIndices x z (τ+14),lowCoordinate x U c z i
  | .inr (h,v,a,j)=>
    let I:=offsetCell 20 (sourceKey (cellWidth h.val) z) v
    if I∈acceptedKeys x z (τ+14) h.val then cellCoefficient c z h.val I a j.val else 0

theorem padded_feature_count (τ r s:ℕ):Fintype.card (FeatureIndex (τ+14) r s)=1+(τ+14+1)*(1681*(r*s)):=by
  simp [FeatureIndex,Offset,Fintype.card_prod,Fintype.card_sum]

theorem padded_feature_synthesis {d r s τ:ℕ} (x:Fin d→ℂ) (U:Fin d→Fin r→ℂ) (c:Fin r→ℂ) (z:ℂ)
    (i:Fin d) (pol:∀ j,‖x j‖≤2) (zr:‖z‖≤2) (sep:∀ a b:Fin d,a≠b → ((2:ℝ)^τ)⁻¹≤‖x a-x b‖):
    (∑ f:FeatureIndex (τ+14) r s,featureVector x U z f i*featureWeight x U c z f)=
      expandedCoordinate x U c z (τ+14) s i:=by
  classical
  let T:=τ+14
  let work(h:ℕ)(I:GridKey):ℂ:=∑ a:Fin r,∑ j∈Finset.range s,cellFeature x U h I a j i*cellCoefficient c z h I a j
  have subset(h:ℕ):acceptedKeys x z T h⊆neighbors 20 (sourceKey (cellWidth h) z):=by
    intro I hit;obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp hit
    exact (selected_cell_location zr (pol j) (Finset.mem_filter.mp hj).2).1
  have onLevel (h:Fin (T+1)):
      (∑ v:Offset 20,∑ a:Fin r,∑ j:Fin s,
        featureVector x U z (Sum.inr (h,v,a,j)) i*featureWeight x U c z (Sum.inr (h,v,a,j)))=
        levelExpansion x U c z T h.val s i:=by
    change (∑ v:Offset 20,∑ a:Fin r,∑ j:Fin s, _)=∑ I∈acceptedKeys x z T h.val,work h.val I
    rw [←neighbor_sum (sourceKey (cellWidth h.val) z) _ (subset h.val) (work h.val)]
    apply Finset.sum_congr rfl
    intro v _
    let I:=offsetCell 20 (sourceKey (cellWidth h.val) z) v
    change (∑ a:Fin r,∑ j:Fin s,(if I∈acceptedKeys x z T h.val then cellFeature x U h.val I a j.val i else 0)*
       (if I∈acceptedKeys x z T h.val then cellCoefficient c z h.val I a j.val else 0))=if I∈acceptedKeys x z T h.val then work h.val I else 0
    by_cases hit:I∈acceptedKeys x z T h.val
    · simp only [hit,ite_true]
      apply Finset.sum_congr rfl
      intro a _
      exact Fin.sum_univ_eq_sum_range (fun j:ℕ=>cellFeature x U h.val I a j i*cellCoefficient c z h.val I a j) s
    · simp [hit]
  have totals:(∑ u:Fin (T+1)×(Offset 20×(Fin r×Fin s)),featureVector x U z (.inr u) i*featureWeight x U c z (.inr u))=
      ∑ h:Fin (T+1),levelExpansion x U c z T h.val s i:=by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro h _
    rw [←onLevel h,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl;intro v _
    rw [Fintype.sum_prod_type]
  rw [Fintype.sum_sum_type]
  change (∑ _u:Unit,(if i∈unresolvedIndices x z (τ+14) then (1:ℂ) else 0)*
      (∑ j∈unresolvedIndices x z (τ+14),lowCoordinate x U c z j))+
      (∑ u:Fin (T+1)×(Offset 20×(Fin r×Fin s)),featureVector x U z (.inr u) i*featureWeight x U c z (.inr u))=_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_unit,one_nsmul]
  rw [singleton_part x z (lowCoordinate x U c z) i sep,totals]
  unfold expandedCoordinate
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun h:ℕ=>levelExpansion x U c z T h s i) (T+1)
end NLARootBatch.MomentGeometry
end
