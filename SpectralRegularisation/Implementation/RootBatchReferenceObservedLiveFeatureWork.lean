module

public import SpectralRegularisation.Implementation.RootBatchReferenceLocalFeatureGroupsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.LocalTarget DeterministicSpectralRegularisation
theorem observed_live_feature {k r s τ M W:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)
    (p:MachineState)(axes:ℕ→Axis)(scene:TargetAxisData x z (τ+14) (r*s) (M*s) W (p.indices 190565) (p.indices 190566) axes)
    (near:NearChoice x z (τ+14) p)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (f:FeatureIndex (τ+14) r s)(nonzero:featureWeight x U c z f≠0):
    ∃ item:ActiveAtlasTerm k r s (τ+14),item.active x z ∧ item.vector x U=featureVector x U z f ∧
      featureInGroup f<(axes (featureGroup f)).active ∧ (axes (featureGroup f)).level=item.height ∧
      (axes (featureGroup f)).first+featureInGroup f=item.slot W:=by
  classical
  rcases f with u|⟨h,o,a,e⟩
  · have any : (unresolvedIndices x z (τ+14)).Nonempty:=by
      by_contra bad
      have empty:unresolvedIndices x z (τ+14)=∅:=Finset.not_nonempty_iff_eq_empty.mp bad
      apply nonzero
      simp [featureWeight,empty]
    obtain ⟨j,jmem⟩:=any
    have selected:firstFar z (x j) (τ+14)=none:=by simpa [unresolvedIndices] using jmem
    obtain ⟨flag,label⟩:=(near.2.1 j).mp selected
    refine ⟨.near j,selected,?_,?_,?_,?_⟩
    · funext i
      have live:i∈unresolvedIndices x z (τ+14) ↔ i=j:=by
        constructor
        · intro hit
          exact unresolved_unique x z sep (by simpa [unresolvedIndices] using hit) selected
        · rintro rfl;exact jmem
      simp [featureVector,ActiveAtlasTerm.vector,live]
    · change 0<(axes ((τ+14+1)*1681)).active
      rw [scene.final];simp [singletonAxis,flag]
    · change (axes ((τ+14+1)*1681)).level=τ+14+1
      rw [scene.final];rfl
    · change (axes ((τ+14+1)*1681)).first+0=W+j.val
      rw [scene.final];simp [singletonAxis,label]
  · let I:=offsetCell 20 (sourceKey (cellWidth h.val) z) o
    let block:=h.val*1681+(stencilPosition o).val
    have bnd:block<(τ+14+1)*1681:=spatial_digit_bound h.isLt (stencil_position_bound o)
    have div:block/1681=h.val:=by dsimp [block];have h0:=stencil_position_bound o;omega
    have key:groupKey (k:=k) z block=I:=physical_group_key z h.val o
    have hit:I∈acceptedKeys x z (τ+14) h.val:=by
      by_contra bad;apply nonzero;simpa only [featureWeight,show offsetCell 20 (sourceKey (cellWidth h.val) z) o=I from rfl,if_neg bad]
    obtain ⟨l,u,bit,range,yes,_,layout⟩:=scene.models block bnd
    rw [div,key] at range yes
    have one:bit=1:=yes.mpr hit
    obtain ⟨s0,_,pole⟩:=Finset.mem_image.mp hit
    have occupied:=range.occupied.mpr ⟨s0,pole⟩
    obtain ⟨i,slot,first,cell⟩:=located_initial_rank range occupied
    let v:Fin (r*s):=⟨a.val*s+e.val,spatial_digit_bound a.isLt e.isLt⟩
    have split:splitTaylor v=(a,e):=flatten_taylor a e
    refine ⟨.taylor h i v,⟨first,by rw [cell];exact hit⟩,?_,?_,?_,?_⟩
    · funext t
      simp only [ActiveAtlasTerm.vector,sourceTaylorFeature,split,cell,featureVector,show offsetCell 20 (sourceKey (cellWidth h.val) z) o=I from rfl,if_pos hit]
    · change v.val<(axes block).active
      rw [layout];simpa [taylorAxis,one] using v.isLt
    · change (axes block).level=h.val
      rw [layout];exact div
    · change (axes block).first+v.val=(h.val*k+i.val)*(r*s)+v.val
      rw [layout];simp [taylorAxis,div,slot]
end NLARootBatch.MomentGeometry
end
