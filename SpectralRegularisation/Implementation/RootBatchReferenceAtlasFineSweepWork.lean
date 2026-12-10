module

public import SpectralRegularisation.Implementation.RootBatchReferenceAtlasLevelControlsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTaylorLevelAreasWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 22000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed
structure AtlasFinePrefix {H:ℕ}(c:AtlasRowScene H)(a:MachineState)(h count v:ℕ)(f:MachineState):Prop where
  cursor:f.indices 192460=c.ptr+2*(v*count)
  level:f.indices 190345=h+v
  grows:a.indices 31≤f.indices 31
  ix:∀z,atlasLevelKept z → f.indices z=a.indices z
  frozen:∀z,z<a.indices 192100 → f.memory z=a.memory z
  outside:∀z,z<a.indices 31 → (∀t,t<v → ¬c.touched t z) → f.memory z=a.memory z
  earlier:∀t,t<v → c.hit t f.memory
theorem exec_atlas_fine_sweep {H:ℕ}(side:Bool)(c:AtlasRowScene H)(h count:ℕ)(a:MachineState)
    (start:a.indices 192467=0)(levels:a.indices 192468=H)(cursor:a.indices 192460=c.ptr)(lev:a.indices 190345=h)
    (old:a.indices 192100≤a.indices 31)(fits:c.arena≤a.indices 31)
    (one:∀j,j<H → ∀g:MachineState,g.indices 192467=j → g.indices 192468=H → AtlasFinePrefix c a h count j g → 
      ∃t f,execute (atlasLevelBody side) t {g with pc:=0}=some f ∧ Halted (atlasLevelBody side) f ∧ t≤c.fee j ∧
        f.indices 192460=g.indices 192460+2*count ∧ f.indices 190345=h+j+1 ∧ f.indices 192467=j+1 ∧
        g.indices 31≤f.indices 31 ∧ (∀z,atlasLevelKept z → f.indices z=g.indices z) ∧
        (∀z,z<a.indices 192100 → f.memory z=g.memory z) ∧ (∀z,z<g.indices 31 → ¬c.touched j z → f.memory z=g.memory z) ∧ c.hit j f.memory):
    ∃t f,execute (coreAtlasLevels side) t {a with pc:=0}=some f ∧ Halted (coreAtlasLevels side) f ∧
      t≤(∑j∈Finset.range H,(c.fee j+2))+1 ∧ AtlasFinePrefix c a h count H f:=by
  let I:=AtlasFinePrefix c a h count
  have initial:I 0 a:=⟨by simpa using cursor,by simpa using lev,le_rfl,fun _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,by intro j b;omega⟩
  have step(j:ℕ)(s:MachineState)(lt:j<H)(v:I j s)(ord:s.indices 192467=j)(num:s.indices 192468=H):
      ∃t f,execute (atlasLevelBody side) t {s with pc:=0}=some f ∧ Halted (atlasLevelBody side) f ∧ t≤c.fee j ∧
        I (j+1) f ∧ f.indices 192467=j+1 ∧ f.indices 192468=H:=by
    obtain ⟨t,f,go,stop,cost,ptr,level,bump,grow,ix,frozen,region,hit⟩:=one j lt s ord num v
    refine ⟨_,_,go,stop,cost,⟨?_,by omega,v.grows.trans grow,fun z kept=>(ix z kept).trans (v.ix z kept),
      fun z low=>(frozen z low).trans (v.frozen z low),?_,?_⟩,bump,(ix _ (by decide +kernel)).trans num⟩
    · rw [ptr,v.cursor,Nat.add_mul,Nat.one_mul];omega
    · intro z fit protect
      exact (region z (fit.trans_le v.grows) (protect j (by omega))).trans (v.outside z fit (fun w wl=>protect w (by omega)))
    · intro w wl
      by_cases now:w=j
      · simpa only [now] using hit
      · have prev:w<j:=by omega
        apply c.stable w _ (v.earlier w prev)
        intro z touched
        exact region z (((c.bounded w (by omega) z touched).trans_le fits).trans_le v.grows) (c.disjoint w (by omega) j lt now z touched)
  obtain ⟨t,f,go,hf,price,done,_,_⟩:=scan_by_local_price 192467 192468 H (atlasLevelBody side) I c.fee step a initial start levels
  exact ⟨_,_,go,hf,price,⟨done.cursor,done.level,done.grows,done.ix,done.frozen,done.outside,done.earlier⟩⟩
end NLARootBatch.MomentGeometry
end
