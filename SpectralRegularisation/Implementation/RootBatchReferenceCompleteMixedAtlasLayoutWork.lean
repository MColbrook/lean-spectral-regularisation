module

public import SpectralRegularisation.Implementation.RootBatchReferenceMixedAtlasWordMembershipWork
public import SpectralRegularisation.Implementation.RootBatchReferenceRecoverAtlasAfterNearWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000
namespace NLARootBatch.MomentGeometry
open Matrix
open scoped Matrix.Norms.L2Operator BigOperators
open NLARootBatch.MomentConstruction DeterministicSpectralRegularisation
def nearAtlasBill {k:ℕ}(x:Fin k→ℂ)(q h i:ℕ):ℕ:=q*((if b:i<k then neighborhoodDegree x h ⟨i,b⟩ else 0)*(58+11*Nat.clog 2 (k+1))+8)+8
def completeNearMoments {k r s:ℕ}(x:Fin k→ℂ)(U:Fin k→Fin r→ℂ)(G:Matrix (Fin k) (Fin k) ℂ)
    (h:ℕ)(i:Fin k)(xs:List (Fin k))(A D W:ℕ)(e:ℝ)(mem:ℕ→ℝ):Prop:=
  ∀b:Fin (r*s),∀j:Fin k,j∈xs → ‖NLAPolynomialDegree.readComplex mem (trueNearAddress A D W k (r*s) h i.val b.val j.val) 0-
    trueNearValue x U G h i j b‖≤e
def mixedGeometryScene {n d p floor top start T r s B E:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{U:Fin (n-d)→Fin r→ℂ}
    {R:ℕ→ℕ→ℂ}{seed feat old a:MachineState}{bk:@FeatureSnapshot n d p floor top start (T+1) r s B E side x U R seed}
    (ctx:AtlasInput bk feat old a)(cap:a.indices 192104+(n-d)≤a.indices 192101):AtlasCellScene (n-d) T where
  cost h j:=(fullGeometryScene ctx).cost h j+nearAtlasBill x (r*s) h j
  arena:=a.indices 192100+2*(a.indices 192101)^2
  touched h j:=atlasColumnRegion (a.indices 192100) (a.indices 192101) (n-d) (r*s) h j
  hit h j mem:=(fullGeometryScene ctx).hit h j mem ∧
    ∀hl:h<T+1,∀jl:j<n-d,∀first:FirstCellRank x h ⟨j,jl⟩,completeNearMoments (s:=s) x U ((tailMatrix d n R)ᴴ*tailMatrix d n R)
      h ⟨j,jl⟩ (bk.record h hl ⟨j,jl⟩ first).rows (a.indices 192100) (a.indices 192101) (a.indices 192104)
      (128*((n-d:ℕ):ℝ)^2*((2:ℝ)^p)⁻¹) mem
  stable:=by
    intro h j m f keep done
    constructor
    · exact (fullGeometryScene ctx).stable h j (fun z yes=>keep z (coarse_touch_in_column ctx.capacity yes)) done.1
    · intro hl jl first
      unfold completeNearMoments
      intro beta y member
      let P:=trueNearAddress (a.indices 192100) (a.indices 192101) (a.indices 192104) (n-d) (r*s) h j beta.val y.val
      have same:NLAPolynomialDegree.readComplex f P 0=NLAPolynomialDegree.readComplex m P 0:=by
        apply read_complex_words
        · exact keep _ (near_word_region (off:=0) cap y.isLt beta.isLt (by decide))
        · exact keep _ (near_word_region (off:=1) cap y.isLt beta.isLt (by decide))
      change ‖NLAPolynomialDegree.readComplex f P 0-_‖≤_;rw [same]
      have accuracy:=done.2 hl jl first
      unfold completeNearMoments at accuracy
      exact accuracy beta y member
  separate:=by
    intro h ht i g gt j different z
    apply atlas_column_separate (atlas_coarse_fits (T:=T) (by omega) i.isLt ctx.capacity)
      (atlas_coarse_fits (T:=T) (by omega) j.isLt ctx.capacity) (different_cell_ordinal i j different)
  live:=by
    intro h ht i z valid
    exact atlas_column_room (atlas_coarse_fits (T:=T) (by omega) i.isLt ctx.capacity) valid
end NLARootBatch.MomentGeometry
end
