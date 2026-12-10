module

public import SpectralRegularisation.Implementation.RootAssemblyMomentPublishOccupiedWindowWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentEveryCachedCellTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators

def indexedLevelPrice (k:ℕ):ℕ:=
  k*(6562*(16*Nat.clog 2 (k+1)+66)+25)+(k*6561)*(34+11*Nat.clog 2 (k+1))+11*k

theorem index_window_clocks {k:ℕ}(key:Fin k→GridKey):
    (∑ I∈occupied key,(indexedWindowClock k (neighborhoodSources 40 key I).card
      (Finset.univ.filter (fun i=>key i=I)).card+1))≤ indexedLevelPrice k:=by
  classical
  let r:=fun I=>(neighborhoodSources 40 key I).card
  let c:=fun I=>(Finset.univ.filter (fun i=>key i=I)).card
  let a:=6562*(16*Nat.clog 2 (k+1)+66)+25
  let b:=34+11*Nat.clog 2 (k+1)
  have count:(occupied key).card≤k:=by simpa [occupied] using (Finset.card_image_le (f:=key) (s:=Finset.univ))
  have rows:(∑I∈occupied key,r I)≤k*6561:=total_neighborhood_lengths 40 key
  have cols:(∑I∈occupied key,c I)=k:=occupied_cell_widths key
  have formula(I:GridKey):indexedWindowClock k (r I) (c I)+1=a+r I*b+11*c I:=by dsimp [indexedWindowClock,a,b];ring
  calc
    _=∑I∈occupied key,(a+r I*b+11*c I):=Finset.sum_congr rfl (fun I _=>formula I)
    _=(occupied key).card*a+(∑I∈occupied key,r I)*b+11*(∑I∈occupied key,c I):=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_mul,Finset.mul_sum]
    _≤k*a+(k*6561)*b+11*k:=by rw [cols];exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right a count) (Nat.mul_le_mul_right b rows)) _
    _=indexedLevelPrice k:=rfl

theorem total_occupied_window_cost {k:ℕ}(key:Fin k→GridKey)(b:ℕ):
    (∑ I∈occupied key,buildWindowCost k b (neighborhoodSources 40 key I).card
      (Finset.univ.filter (fun i=>key i=I)).card)≤ indexedLevelPrice k+k*k*(85+22*Nat.clog 2 k)+k*(118362+9*b):=by
  simp only [buildWindowCost,Finset.sum_add_distrib]
  have ix:=index_window_clocks key
  simp only [Finset.sum_add_distrib] at ix
  have block:=all_cached_cell_clocks key b
  omega
end NLARootBatch.MomentConstruction
end
