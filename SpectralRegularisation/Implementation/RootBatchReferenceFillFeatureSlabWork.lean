module

public import SpectralRegularisation.Implementation.RootBatchReferenceAdvanceFeaturePrefixWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 16000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction NLABalancedRecoveryStageSequence

def fillFeatureSlab (side:Bool):=indexedSpatialSweep (featureRankStep side)
def featureRankBill {k:ℕ} (x:Fin k→ℂ) (top r s h j:ℕ):ℕ:=
  if ok:j<k then featureRankPrice k top r s (occupiedDegree x h ⟨j,ok⟩) else 0

theorem fill_feature_slab {n d p floor top start levels r s B E:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a:MachineState}
    (book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a)
    (lev:a.indices 190345=0) (row:a.indices 190521=0) (count:a.indices 190522=n-d)
    (height:a.indices 190524=levels) (radix:a.registers 190368=1) (front:a.indices 31=E):
    ∃ t f,execute (fillFeatureSlab side) t {a with pc:=0}=some f ∧ Halted (fillFeatureSlab side) f ∧
      t≤(∑h∈Finset.range levels,((∑j∈Finset.range (n-d),(featureRankBill x top r s h j+2))+9))+1 ∧
      FeaturePrefix book levels 0 f ∧
      ∀ h (hl:h<levels) (j:Fin (n-d)) (first:FirstCellRank x h j) i (il:i<(book.record h hl j first).cols.length)
        (c:Fin r) (e:Fin s),NLAPolynomialDegree.readComplex f.memory (featureSlabSlot B (n-d) (r*s) h j.val) ((i*r+c.val)*s+e.val)=
          cellFeature x U h (sortedRankCell x h j) c e.val (book.record h hl j first).cols[i]:=by
  let state:=fun h j g=>FeaturePrefix book h j g
  have init:state 0 0 a:=by
    refine ⟨lev,row,count,height,by simpa using radix,front,fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl,?_⟩
    intro h _ j first before
    rcases before with lt|⟨_,lt⟩ <;> omega
  have loop(h j:ℕ)(g:MachineState)(hl:h<levels)(jl:j<n-d)(v:state h j g):
      ∃ t f,execute (featureRankStep side) t {g with pc:=0}=some f ∧ Halted (featureRankStep side) f ∧
      t≤featureRankBill x top r s h j ∧ state h (j+1) f:=by
    obtain ⟨t,f,go,hf,price,done⟩:=advance_feature_prefix book ⟨j,jl⟩ v hl
    exact ⟨t,f,go,hf,by simpa only [featureRankBill,dif_pos jl] using price,done⟩
  obtain ⟨t,f,go,hf,price,result⟩:=run_indexed_spatial_sweep (featureRankStep side) (n-d) levels state
    (featureRankBill x top r s) (fun _ _ _ v st=>feature_prefix_pc st v)
    (fun _ _ _ st=>⟨st.level,st.cursor,st.count,st.total⟩) loop (fun _ _ _ st=>feature_prefix_next st) a init
  exact ⟨t,f,go,hf,price,result,fun h hl j first=>result.computed h hl j first (Or.inl hl)⟩
end NLARootBatch.MomentGeometry
end
