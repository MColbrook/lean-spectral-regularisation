module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialSpentWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramRankStepWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentAdvanceCachePrefixWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialPrefixLevelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped BigOperators
def cacheSpatialLevels (side:Bool):=indexedSpatialSweep (gramRankStep side)
def spatialRankBill {k:ℕ}(b:ℕ)(x:Fin k→ℂ)(h j:ℕ):ℕ:=
  if hj:j<k then 40+conditionalClock b x h ⟨j,hj⟩ else 0

theorem fill_spatial_levels (side:Bool){n d p floor levels start:ℕ}(x:Fin (n-d)→ℂ)(R:ℕ→ℕ→ℂ)(a:MachineState)
    (physical:SpatialCacheInput p floor start levels side x R a)
    (h:a.indices 190345=0)(j:a.indices 190521=0)(k:a.indices 190522=n-d)(H:a.indices 190524=levels)(one:a.registers 190368=1):
    ∃t f,execute (cacheSpatialLevels side) t {a with pc:=0}=some f ∧ Halted (cacheSpatialLevels side) f ∧
      t≤(∑u∈Finset.range levels,((∑v∈Finset.range (n-d),(spatialRankBill (momentPackingBits n p) x u v+2))+9))+1 ∧
      SpatialCachePrefix p floor levels side x R a levels 0 f ∧ f.indices 31=a.indices 31+spentAt x levels 0:=by
  let I:=fun h j (s:MachineState)=>SpatialCachePrefix p floor levels side x R a h j s ∧ s.indices 31=a.indices 31+spentAt x h j
  have keep(u v:ℕ)(s:MachineState)(w:I u v s):=
    And.intro w.1.level (And.intro w.1.row (And.intro w.1.dimension w.1.total))
  have step(u v:ℕ)(s:MachineState)(hu:u<levels)(hv:v<n-d)(w:I u v s):
      ∃t f,execute (gramRankStep side) t {s with pc:=0}=some f ∧ Halted (gramRankStep side) f ∧
        t≤spatialRankBill (momentPackingBits n p) x u v ∧ I u (v+1) f:=by
    let i:Fin (n-d):=⟨v,hv⟩
    let s0:MachineState:={s with pc:=0}
    have w0:SpatialCachePrefix p floor levels side x R a u v s0:=w.1.pc 0
    have base:s0.indices (gramDirectoryPort side)=a.indices (gramDirectoryPort side):=by
      cases side <;>exact w0.idx _ (by decide) (by decide)
    have addr:recordOf side s0=descriptorAddress (a.indices (gramDirectoryPort side)) (n-d) u v:=by
      unfold recordOf;rw [base,w0.dimension,w0.level,w0.row]
    have slot:recordOf side s0+12≤floor:=by rw [addr];exact (slot_fits hu hv).trans physical.endBefore
    obtain ⟨t,f,ex,hf,price,written,top,old,next,ix,rr⟩:=
      run_gram_rank side x i s0 rfl physical.norm (physical.current_level w0 hu) w0.row R
        (physical.current_bank w0) ((w0.idx _ (by decide) (by decide)).trans physical.width) physical.order
        ((w0.idx _ (by decide) (by decide)).trans physical.bits) ((w0.reg _ (by decide) (by decide)).trans physical.shift)
        ((w0.reg _ (by decide) (by decide)).trans physical.radix) slot (physical.floorLive.trans w0.grown)
    have grow:s0.indices 31≤f.indices 31:=by rw [top];exact Nat.le_add_right _ _
    exact ⟨t,f,ex,hf,by simpa [spatialRankBill,hv,i] using price,
      advance_cache_prefix w0 hu hv physical.endBefore _ addr old written grow next ix rr,by
        change f.indices 31=a.indices 31+spentAt x u (i.val+1);rw [spent_rank,top];change s.indices 31+_=a.indices 31+_;rw [w.2];change a.indices 31+spentAt x u v+conditionalSpace x u i=a.indices 31+(spentAt x u v+conditionalSpace x u i);exact Nat.add_assoc _ _ _⟩
  have next(u:ℕ)(s:MachineState)(_hu:u<levels)(w:I u (n-d) s):I (u+1) 0 (spatialNextState s):=by
    refine ⟨cache_prefix_next_level w.1,?_⟩
    obtain ⟨_,_,_,_,_,_,ix,_⟩:=advance_spatial_level s
    rw [ix 31 (by decide),spent_level];exact w.2
  exact run_indexed_spatial_sweep (gramRankStep side) (n-d) levels I _ (fun _ _ _ pc w=>⟨w.1.pc pc,w.2⟩)
    keep step next a ⟨cache_prefix_initial side x R a h j k H one,by simp [spent_initial]⟩
end NLARootBatch.MomentConstruction
end
