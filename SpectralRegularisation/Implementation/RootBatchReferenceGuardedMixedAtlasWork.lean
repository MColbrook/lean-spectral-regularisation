module

public import SpectralRegularisation.Implementation.RootBatchReferenceOccupiedMixedAtlasWork
public import SpectralRegularisation.Implementation.RootBatchReferenceMixedAtlasRanksWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 27000
set_option maxHeartbeats 2000000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLARootBatch.Packed NLABalancedRecoveryStageSequence
theorem guarded_mixed_atlas {n d p floor top start T r s B E h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a g:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(growth:a.indices 31≤g.indices 31)(idx:∀z,mixedAtlasKept z → g.indices z=a.indices z)
    (mem:∀z,z<a.indices 192100 → g.memory z=a.memory z)
    (width:a.indices 192104=(T+1)*(n-d)*(r*s))(room:a.indices 192104+(n-d)≤a.indices 192101)(pc:g.pc=0)(hl:h<T+1)(i:Fin (n-d))
    (ord:g.indices 190345=h)(pos:g.indices 190521=i.val)(dim:g.indices 190522=n-d)
    (flag:g.indices 190510=1 ↔ FirstCellRank x h i)(bit:g.indices 190510=0 ∨ g.indices 190510=1)(zero:g.indices 190528=0):
    let c:=mixedGeometryScene ctx room
    ∃t f,execute (spatialBranch (occupiedAtlasBlock side)) t g=some f ∧ Halted (spatialBranch (occupiedAtlasBlock side)) f ∧
      t+49≤c.cost h i.val ∧ g.indices 31≤f.indices 31 ∧
      (∀z,coarseAtlasKept z → coarseFetchKeeps z → singletonBetaIndexPrivate (some z)=false → f.indices z=g.indices z) ∧
      (∀z,z<a.indices 192100 → f.memory z=g.memory z) ∧
      (∀z,z<g.indices 31 → ¬c.touched h i.val z → f.memory z=g.memory z) ∧ c.hit h i.val f.memory:=by
  classical
  intro c
  by_cases yes:FirstCellRank x h i
  · have localCtx:=ctx.recover growth idx mem
    have same:AtlasCurrent g g:=⟨le_rfl,fun _ _=>rfl,fun _ _=>rfl⟩
    have wb:=idx 192104 (by decide +kernel)
    have ab:=idx 192100 (by decide +kernel)
    have db:=idx 192101 (by decide +kernel)
    obtain ⟨t,b,ex,hb,price,grow,ix,low,other,tay,near⟩:=run_occupied_mixed_atlas localCtx same pc hl i yes ord pos dim
      (wb.trans width) (by rw [wb,db];exact room)
    obtain ⟨go,stop⟩:=spatial_branch_true (occupiedAtlasBlock side) g b t pc (flag.mpr yes) zero ex hb
    have count:(bk.record h hl i yes).rows.length=neighborhoodDegree x h i:=cached_neighborhood_count _ yes
    refine ⟨_,_,go,stop,?_,grow,ix,fun z zo=>low z (ab.symm ▸ zo),?_,?_,?_⟩
    · change 1+t+1+49≤atlasGeometryBill x T top (r*s) h i.val+nearAtlasBill x (r*s) h i.val
      rw [count] at price;unfold atlasGeometryBill nearAtlasBill;rw [dif_pos i.isLt];have eq:(⟨i.val,i.isLt⟩:Fin (n-d))=i:=rfl
      rw [eq];omega
    · intro z fit away
      apply other z fit
      rw [ab,db];exact away
    · intro ht jl first v le hi
      rw [ab,db] at tay;exact tay v le hi
    · intro ht jl first
      rw [ab,db,wb] at near;exact near
  · have off:g.indices 190510=0:=bit.resolve_right (fun on=>yes (flag.mp on))
    obtain ⟨go,stop⟩:=spatial_branch_false (occupiedAtlasBlock side) g pc off
    refine ⟨1,_,go,stop,?_,le_rfl,fun _ _ _ _=>rfl,fun _ _=>rfl,fun _ _ _=>rfl,?_,?_⟩
    · change 1+49≤atlasGeometryBill x T top (r*s) h i.val+nearAtlasBill x (r*s) h i.val;unfold atlasGeometryBill;omega
    · intro _ _ no;exact False.elim (yes no)
    · intro _ _ no;exact False.elim (yes no)
end NLARootBatch.MomentGeometry
end
