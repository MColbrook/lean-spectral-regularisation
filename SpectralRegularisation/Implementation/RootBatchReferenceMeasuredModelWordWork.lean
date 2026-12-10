module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedLiveFeatureWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGramContextWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
namespace NLARootBatch.MomentGeometry
open NLARootBatch.LocalTarget DeterministicSpectralRegularisation
def featurePairEntry {T r s:ℕ}(a b:FeatureIndex T r s):LocalEntry:=
  ⟨featureGroup a,featureGroup b,featureInGroup a,featureInGroup b⟩
theorem feature_in_group_fits {T r s M:ℕ}(bounds:r≤M)(f:FeatureIndex T r s):
    featureGroup f≤(T+1)*1681 ∧ featureInGroup f<localBlockSize ((T+1)*1681) (M*s) (featureGroup f):=by
  rcases f with u|⟨h,o,a,e⟩
  · exact ⟨le_rfl,by simp [featureInGroup,featureGroup,localBlockSize]⟩
  · have small:=spatial_digit_bound h.isLt (stencil_position_bound o)
    refine ⟨small.le,?_⟩
    have no:h.val*1681+(stencilPosition o).val≠(T+1)*1681:=small.ne
    change a.val*s+e.val < (if h.val*1681+(stencilPosition o).val=(T+1)*1681 then 1 else M*s)
    split
    · contradiction
    · exact spatial_digit_bound (a.isLt.trans_le bounds) e.isLt
theorem measured_model_word {k r s τ M W:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(c:Fin r→ℂ)(z:ℂ)
    (p:MachineState)(axes:ℕ→Axis)(scene:TargetAxisData x z (τ+14) (r*s) (M*s) W (p.indices 190565) (p.indices 190566) axes)
    (near:NearChoice x z (τ+14) p)(sep:∀i j:Fin k,i≠j → ((2:ℝ)^τ)⁻¹≤‖x i-x j‖)
    (out A D:ℕ)(mem:ℕ→ℝ)(G:Matrix (Fin k) (Fin k) ℂ)(err:ℝ)
    (entries:∀i j:ActiveAtlasTerm k r s (τ+14),i.active x z → j.active x z →
      ‖i.entry mem A D W j-gramVectorPair G (i.vector x U) (j.vector x U)‖≤err)
    (a b:FeatureIndex (τ+14) r s)(nz:featureWeight x U c z a≠0)(nz':featureWeight x U c z b≠0):
    ‖modelWord out ((τ+14+1)*1681) (M*s) A D axes mem (featurePairEntry a b)-
      gramVectorPair G (featureVector x U z a) (featureVector x U z b)‖≤err:=by
  obtain ⟨i,hi,ui,ai,li,si⟩:=observed_live_feature x U c z p axes scene near sep a nz
  obtain ⟨j,hj,uj,aj,lj,sj⟩:=observed_live_feature x U c z p axes scene near sep b nz'
  have eq:modelWord out ((τ+14+1)*1681) (M*s) A D axes mem (featurePairEntry a b)=i.entry mem A D W j:=by
    simp only [modelWord,modelBlock,featurePairEntry,axisBlock,Block.entry,Block.source,ai,aj,and_self,ite_true,
      li,lj,si,sj,ActiveAtlasTerm.entry,Bool.false_eq_true,ite_false]
  rw [eq,←ui,←uj]
  exact entries i j hi hj
end NLARootBatch.MomentGeometry
end
