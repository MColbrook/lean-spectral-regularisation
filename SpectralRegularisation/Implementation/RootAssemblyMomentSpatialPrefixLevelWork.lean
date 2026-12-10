module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCacheInvariantWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed

theorem cache_prefix_initial {n d p floor levels:ℕ}(side:Bool)(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)
    (h:a.indices 190345=0)(j:a.indices 190521=0)(k:a.indices 190522=n-d)(H:a.indices 190524=levels)(one:a.registers 190368=1):
    SpatialCachePrefix p floor levels side x R a 0 0 a:=by
  refine ⟨h,j,k,H,by simpa using one,fun _ _ _=>rfl,fun _ _ _=>rfl,le_rfl,fun _ _ _=>rfl,?_⟩
  intro g r prev _;rcases prev with a|⟨_,b⟩ <;>omega

theorem cache_prefix_next_level {n d p floor levels h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}
    (now:SpatialCachePrefix p floor levels side x R a h (n-d) s):
    SpatialCachePrefix p floor levels side x R a (h+1) 0 (spatialNextState s):=by
  obtain ⟨_,_,zero,level,power,mem,idx,reg⟩:=advance_spatial_level s
  have top:(spatialNextState s).indices 31=s.indices 31:=idx _ (by decide)
  refine ⟨level.trans (congrArg (·+1) now.level),zero,(idx _ (by decide)).trans now.dimension,
    (idx _ (by decide)).trans now.total,?_,?_,?_,top.symm ▸ now.grown,?_,?_⟩
  · rw [power,now.power,pow_succ,mul_comm]
  · intro i hi ne
    have safe:∀i∈sweepInts,i≠190345 → i∉[190521,190529,190345]:=by decide +kernel
    exact (idx i (safe i hi ne)).trans (now.idx i hi ne)
  · intro i hi ne;exact (reg i ne).trans (now.reg i hi ne)
  · intro z lo outside;exact (congrFun mem z).trans (now.preExisting z lo outside)
  · intro g r earlier first;rw [mem,top]
    apply now.known _ _ _ first
    rcases earlier with lt|⟨_,bad⟩
    · by_cases eq:g=h
      · exact Or.inr ⟨eq,r.isLt⟩
      · exact Or.inl (by omega)
    · omega
end NLARootBatch.MomentConstruction
end
