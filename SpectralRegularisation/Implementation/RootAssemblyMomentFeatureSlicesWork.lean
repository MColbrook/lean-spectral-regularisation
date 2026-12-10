module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductSweepFramesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPhysicalFirstRankTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry

theorem StaticFeatureCache.cell_slice_exists {n d p floor start levels feat q:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
    (physical:StaticFeatureCache p floor start levels feat q side x R a)(controls:ProductCacheControls n d p start a)(h:ℕ)(valid:h<levels)(i:Fin (n-d)):
    ∃ l u B m,CellSlice x h (sortedRankCell x h i) l u B m:=by
  let I:=sortedRankCell x h i
  let state:MachineState:={a with pc:=0,indices:=Function.update a.indices 190345 h,registers:=Function.update (Function.update (Function.update a.registers 190368 ((2:ℝ)^h)) 190495 (I.1:ℝ)) 190496 (I.2:ℝ)}
  have wk:WindowReady x h start I state:=by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,physical.storedLevel h valid⟩
    all_goals simp only [state,Function.update_apply]
    all_goals first | exact controls.dim | exact controls.stride | exact controls.startAddr | exact controls.depth |
      exact controls.leaves | exact physical.knownLevel h valid | rfl
  obtain ⟨_,f,w,_,_,_,_,_,_,_⟩:=make_cell_lists x h start I state rfl physical.originalNorm wk
  obtain ⟨u,slice⟩:=w.rankSlice
  exact ⟨_,u,_,_,slice⟩
end NLARootBatch.MomentConstruction
end
