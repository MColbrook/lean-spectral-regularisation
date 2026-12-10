module

public import SpectralRegularisation.Implementation.RootAssemblyMomentAllSpatialProductsWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentFeatureSlicesWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentOccupiedProductPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace NLARootBatch.MomentConstruction
open DeterministicSpectralRegularisation NLARootBatch.Packed NLARootBatch.MomentGeometry
open scoped BigOperators
variable {n d p floor start levels feat q base:ℕ}{side:Bool}{x:Fin (n-d)→ℂ}{R:ℕ→ℕ→ℂ}{a:MachineState}
theorem physical_product_level_price (book:StaticFeatureCache p floor start levels feat q side x R a)
    (controls:ProductCacheControls n d p start a)(h:ℕ)(hl:h<levels):
    (∑j∈Finset.range (n-d),(productRankBill book base h j+2))≤pricedProductLevel (n-d) q levels base (momentPackingBits n p):=by
  classical
  let k:=n-d
  let key:=spatialKeys x h
  let b:=momentPackingBits n p
  let owners:Finset (Fin (n-d)):=Finset.univ.filter (FirstCellRank x h)
  let fee:=fun I=>q*(columnLoopBill k q levels base (neighborhoodSources 40 key I).card (Finset.univ.filter (fun i=>key i=I)).card b+2)
  have pay(j:Fin (n-d)):productRankBill book base h j.val+2≤47+(if FirstCellRank x h j then fee (sortedRankCell x h j) else 0):=by
    simp only [productRankBill,dif_pos hl,dif_pos j.isLt]
    by_cases first:FirstCellRank x h j
    · have lens:=published_window_lengths (book.record h hl j first)
      simp only [conditionalFeatureTime,dif_pos first,if_pos first,lens.1,lens.2]
      dsimp only [fee,key,k,b,canonicalRows,canonicalCols];omega
    · simp [conditionalFeatureTime,first]
  have injection:(∑j∈owners,fee (sortedRankCell x h j))≤∑I∈occupied key,fee I:=
    sum_first_rows x owners fee (fun u hi=>(Finset.mem_filter.mp hi).2) (fun u _=>book.cell_slice_exists controls h hl u)
  rw [Finset.sum_range]
  calc
    _≤∑ j : Fin (n-d),(47+(if FirstCellRank x h j then fee (sortedRankCell x h j) else 0)):=Finset.sum_le_sum (fun j _=>pay j)
    _=47*(n-d)+∑j∈owners,fee (sortedRankCell x h j):=by simp [owners,Finset.sum_add_distrib,Finset.sum_filter,Nat.mul_comm]
    _≤_:=Nat.add_le_add_left (injection.trans (occupied_products_price key q levels base b)) _
end NLARootBatch.MomentConstruction
end
