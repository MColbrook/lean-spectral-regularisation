module

public import SpectralRegularisation.Implementation.RootBatchReferenceFeatureRankPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

theorem bare_feature_skip {k h base:ℕ} (side:Bool) (x:Fin k→ℂ) (j:Fin k) (a:MachineState)
    (pc:a.pc=0) (ready:SpatialLevelReady x h base a) (jit:a.indices 190521=j.val) (skip:¬FirstCellRank x h j):
    ∃ t f,execute (guardedFeature side) t a=some f ∧ Halted (guardedFeature side) f ∧ t≤38 ∧
      f.memory=a.memory ∧ (∀ q,q∉rankIndexChanges → f.indices q=a.indices q) ∧
      ∀ q,q∉rankRealChanges → f.registers q=a.registers q:=by
  obtain ⟨t,b,pre,hb,tc,bm,_,flag,bin,_,bi,br⟩:=prepare_spatial_rank x h base j a pc ready jit
  have off:b.indices 190510=0:=bin.resolve_right (mt flag.mp skip)
  let e:MachineState:={b with pc:=0}
  obtain ⟨go,stop⟩:=spatial_branch_false (buildPublishedFeature side) e rfl off
  exact ⟨_,_,execute_sequence _ _ _ _ _ _ _ pre hb go,halted_sequence _ _ _ stop,by omega,bm,bi,br⟩
end NLARootBatch.MomentGeometry
end
