module

public import SpectralRegularisation.Implementation.RootAssemblyMomentSpatialCapacityWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentCacheSpatialGramCellWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators

theorem all_cached_cell_clocks {k:ℕ} (key:Fin k→GridKey)(b:ℕ):
    (∑ I∈occupied key,cacheCellClock k b (neighborhoodSources 40 key I).card
      (Finset.univ.filter (fun i=>key i=I)).card)≤k*k*(85+22*Nat.clog 2 k)+k*(118362+9*b):=by
  classical
  let r:=fun I=>(neighborhoodSources 40 key I).card
  let c:=fun I=>(Finset.univ.filter (fun i=>key i=I)).card
  let a:=85+22*Nat.clog 2 k
  let z:=9*b+240
  have num:(occupied key).card≤k:=by simpa [occupied] using (Finset.card_image_le (f:=key) (s:=Finset.univ))
  have rows:(∑ I∈occupied key,r I)≤k*6561:=total_neighborhood_lengths 40 key
  have cols:(∑ I∈occupied key,c I)=k:=occupied_cell_widths key
  have area:(∑ I∈occupied key,r I*c I)≤k*k:=retained_gram_entries_per_level key
  have word(I:GridKey):cacheCellClock k b (r I) (c I)=r I*c I*a+r I*18+c I*24+z:=by
    dsimp [cacheCellClock,a,z];ring
  calc
    _=∑ I∈occupied key,(r I*c I*a+r I*18+c I*24+z):=Finset.sum_congr rfl (fun I _=>word I)
    _=(∑ I∈occupied key,r I*c I)*a+(∑ I∈occupied key,r I)*18+(∑ I∈occupied key,c I)*24+(occupied key).card*z:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_mul]
    _≤k*k*a+(k*6561)*18+k*24+k*z:=by
      rw [cols];exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul_right a area)
        (Nat.mul_le_mul_right 18 rows)) _) (Nat.mul_le_mul_right z num)
    _=_:=by dsimp [z,a];ring
end NLARootBatch.MomentConstruction
end
