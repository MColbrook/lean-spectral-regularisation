module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPhysicalProductPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.Packed
open scoped BigOperators
variable {n d p floor start levels feat q base:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
theorem priced_all_feature_products (book:StaticFeatureCache p floor start levels feat q side x R a)
    (lay:ProductLayout base feat (n-d) q levels a)(controls:ProductCacheControls n d p start a)
    (lev:a.indices 190345=0)(rank:a.indices 190521=0)(size:a.indices 190522=n-d)(tot:a.indices 190524=levels)
    (one:a.registers 190368=1)(fresh:a.indices 31≤base):
    ∃t f,execute (allSpatialProducts side) t {a with pc:=0}=some f ∧ Halted (allSpatialProducts side) f ∧
        t≤levels*(pricedProductLevel (n-d) q levels base (momentPackingBits n p)+9)+4 ∧
        f.indices 31=productSlabEnd base (n-d) q levels ∧
        (∀z,z<a.indices 31 → f.memory z=a.memory z) ∧
        ∀h(hl:h<levels)(j:Fin (n-d))(first:FirstCellRank x h j),
          ComputedColumns p floor (descriptorAddress book.directory (n-d) h j.val) base q h q j
             (book.record h hl j first) (book.vector h j) f:=by
  obtain ⟨t,f,ex,hh,paid,top,old,all⟩:=all_feature_products book lay controls lev rank size tot one fresh
  have bound:(∑h∈Finset.range levels,((∑j∈Finset.range (n-d),(productRankBill book base h j+2))+9))≤
      levels*(pricedProductLevel (n-d) q levels base (momentPackingBits n p)+9):=by
    calc
      _≤∑_h∈Finset.range levels,(pricedProductLevel (n-d) q levels base (momentPackingBits n p)+9):=
        Finset.sum_le_sum (fun h hl=>Nat.add_le_add_right (physical_product_level_price book controls h (Finset.mem_range.mp hl)) 9)
      _=_:=by simp [nsmul_eq_mul]
  exact ⟨t,f,ex,hh,paid.trans (Nat.add_le_add_right bound 4),top,old,all⟩
end NLARootBatch.MomentConstruction
end
