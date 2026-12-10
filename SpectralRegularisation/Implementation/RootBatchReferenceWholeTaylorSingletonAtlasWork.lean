module

public import SpectralRegularisation.Implementation.RootBatchReferenceExecuteMixedAtlasRankWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMixedAtlasTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
theorem computed_mixed_atlas {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(lev:a.indices 190345=0)(rank:a.indices 190521=0)(dim:a.indices 190522=n-d)(tot:a.indices 190524=T+1)
    (width:a.indices 192104=(T+1)*(n-d)*(r*s))(cap:a.indices 192104+(n-d)≤a.indices 192101):
    let k:=n-d
    let q:=r*s
    let A:=a.indices 192100
    let D:=a.indices 192101
    let W:=a.indices 192104
    let G:=(tailMatrix d n R)ᴴ*tailMatrix d n R
    ∃t f,execute (sweepMixedMoments side) t {a with pc:=0}=some f ∧ Halted (sweepMixedMoments side) f ∧
      t≤((T+1)*((T+1)*(6561*k*ticketRowRate k top q+10*k)+k*(99*Nat.clog 2 (top+1)+252)+9)+1)+extraNearPrice T k q ∧
      a.indices 31≤f.indices 31 ∧ (∀i,mixedAtlasKept i → f.indices i=a.indices i) ∧ (∀z,z<A → f.memory z=a.memory z) ∧
      (∀z,z<a.indices 31 → (∀h,h≤T → ∀i:Fin k,¬atlasColumnRegion A D k q h i.val z) → f.memory z=a.memory z) ∧
      ∀h (ht:h≤T)(i:Fin k)(first:FirstCellRank x h i),
        (∀g,h≤g → g≤T → completeLevelMoment (s:=s) x U G h g i (bk.record h (by omega) i first).rows A D (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory) ∧
        completeNearMoments (s:=s) x U G h i (bk.record h (by omega) i first).rows A D W (128*(k:ℝ)^2*((2:ℝ)^p)⁻¹) f.memory:=by
  intro k q A D W G
  let c:=mixedGeometryScene ctx cap
  obtain ⟨t,f,go,hf,fee,out,valid⟩:=indexed_mixed_atlas_ranks (mixedAtlasRank side) c a lev rank dim tot ctx.arena
    (fun h hi i g state=>execute_mixed_atlas_rank ctx width cap hi i state)
  have total:t≤((T+1)*((T+1)*(6561*k*ticketRowRate k top q+10*k)+k*(99*Nat.clog 2 (top+1)+252)+9)+1)+extraNearPrice T k q:=
    fee.trans (mixed_atlas_tariff x (fun h hl i _=>ctx.ranges h hl i))
  exact ⟨t,f,go,hf,total,out.grows,out.ix,out.frozen,fun z low keep=>out.outside z low (fun h hl i _=>keep h hl i),
    fun h hl i yes=>⟨(valid h hl i).1 (by omega) i.isLt yes,(valid h hl i).2 (by omega) i.isLt yes⟩⟩
end NLARootBatch.MomentGeometry
end
