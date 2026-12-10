module

public import SpectralRegularisation.Implementation.RootAssemblyMomentOccupiedFeatureProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentInspectProductPrefixWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialOccupiedBranchWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
open scoped BigOperators
variable {n d p floor start levels feat q base h:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a s:MachineState}

noncomputable def conditionalFeatureTime (book:StaticFeatureCache p floor start levels feat q side x R a)
    (base h:ℕ)(hl:h<levels)(j:Fin (n-d)):ℕ:=by
  classical
  exact if first:FirstCellRank x h j then
    q*(columnLoopBill (n-d) q levels base (book.record h hl j first).rows.length (book.record h hl j first).cols.length
       (momentPackingBits n p)+2)+5 else 1

theorem branch_feature_products (book:StaticFeatureCache p floor start levels feat q side x R a)
    (j:Fin (n-d))(hl:h<levels)(pc:s.pc=0)
    (lay:ProductLayout base feat (n-d) q levels a)(controls:ProductCacheControls n d p start a)
    (w:ProductSweepPrefix book base h j.val s)(flag:s.indices 190510=1 ↔ FirstCellRank x h j)
    (binary:s.indices 190510=0 ∨ s.indices 190510=1)(zero:s.indices 190528=0):
    ∃t f,execute (spatialBranch (cellProducts side)) t s=some f ∧ Halted (spatialBranch (cellProducts side)) f ∧
        t≤conditionalFeatureTime book base h hl j ∧ ProductRankEffect book base h hl j s f:=by
  classical
  by_cases yes:FirstCellRank x h j
  · obtain ⟨t,f,ex,hh,paid,state⟩:=occupied_feature_products book j hl yes pc lay controls w
    obtain ⟨use,done⟩:=spatial_branch_true (cellProducts side) s f t pc (flag.mpr yes) zero ex hh
    exact ⟨_,_,use,done,by simp only [conditionalFeatureTime,dif_pos yes];omega,state.transfer rfl rfl rfl⟩
  · obtain ⟨use,done⟩:=spatial_branch_false (cellProducts side) s pc (binary.resolve_right (fun z=>yes (flag.mp z)))
    refine ⟨_,_,use,done,by simp [conditionalFeatureTime,yes],le_rfl,w.next.trans (product_rank_mono ..),
      fun _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl,?_⟩
    intro falsehood;exact (yes falsehood).elim
end NLARootBatch.MomentConstruction
end
