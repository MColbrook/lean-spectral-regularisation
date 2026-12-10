module

public import SpectralRegularisation.Implementation.RootAssemblyMomentProductColumnStepWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCapacityWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentIndexedWindowLengthsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators
theorem published_window_lengths {n d p floor ptr top h:ℕ}{x:Fin (n-d)→ℂ}{j:Fin (n-d)}{R:ℕ→ℕ→ℂ}{mem:ℕ→ℝ}
    (w:PublishedWindow p floor ptr top x h j R mem):w.rows.length=canonicalRows x h j ∧ w.cols.length=canonicalCols x h j:=by
  classical
  have rows:w.rows.toFinset=neighborhoodSources 40 (spatialKeys x h) (sortedRankCell x h j):=by
    ext i;simp only [List.mem_toFinset,neighborhoodSources,Finset.mem_filter,Finset.mem_univ,true_and];exact w.rowKeys i
  have cols:w.cols.toFinset=Finset.univ.filter (fun i=>spatialKeys x h i=sortedRankCell x h j):=by
    ext i;simp only [List.mem_toFinset,Finset.mem_filter,Finset.mem_univ,true_and];exact w.colKeys i
  exact ⟨(List.toFinset_card_of_nodup w.uniqueR).symm.trans (congrArg Finset.card rows),
    (List.toFinset_card_of_nodup w.uniqueC).symm.trans (congrArg Finset.card cols)⟩

def pricedProductLevel (k q levels base b:ℕ):ℕ:=
  47*k+q*((k*6561)*(728*b+138)+k*(728*b+176)+k*(99*Nat.clog 2 (productSlabEnd base k q levels+1)+408))

theorem occupied_products_price {k:ℕ}(key:Fin k→GridKey)(q levels base b:ℕ):
    (∑I∈occupied key,q*(columnLoopBill k q levels base (neighborhoodSources 40 key I).card
      (Finset.univ.filter (fun i=>key i=I)).card b+2))≤q*((k*6561)*(728*b+138)+k*(728*b+176)+k*(99*Nat.clog 2 (productSlabEnd base k q levels+1)+408)):=by
  classical
  let r:=fun I=>(neighborhoodSources 40 key I).card
  let c:=fun I=>(Finset.univ.filter (fun i=>key i=I)).card
  let z:=99*Nat.clog 2 (productSlabEnd base k q levels+1)+408
  have num:(occupied key).card≤k:=by simpa [occupied] using (Finset.card_image_le (f:=key) (s:=Finset.univ))
  have rows:(∑ I∈occupied key,r I)≤k*6561:=total_neighborhood_lengths 40 key
  have cols:(∑ I∈occupied key,c I)=k:=occupied_cell_widths key
  have word(I:GridKey):columnLoopBill k q levels base (r I) (c I) b+2=r I*(728*b+138)+c I*(728*b+176)+z:=by
    unfold columnLoopBill productBill;dsimp only [z];ring
  rw [←Finset.mul_sum]
  apply Nat.mul_le_mul_left
  calc
    _=∑ I∈occupied key,(r I*(728*b+138)+c I*(728*b+176)+z):=Finset.sum_congr rfl (fun I _=>word I)
    _=(∑ I∈occupied key,r I)*(728*b+138)+(∑ I∈occupied key,c I)*(728*b+176)+(occupied key).card*z:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_mul]
    _≤_:=by rw [cols];exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_right _ rows) _) (Nat.mul_le_mul_right _ num)
end NLARootBatch.MomentConstruction
end
