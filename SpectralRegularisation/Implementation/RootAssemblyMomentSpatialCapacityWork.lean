module

public import SpectralRegularisation.Implementation.RootAssemblyMomentDistinctCellTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators

/-- Per occupied cell, count both ordinal lists, its inverse positions, the two dense signed planes, and both packed column/bias pairs. -/
def spatialCellSpace (k rows cols:ℕ):ℕ:=k+3*(rows+cols)+2*(rows*cols)

theorem occupied_cell_widths {k:ℕ}(key:Fin k→GridKey):
    (∑ I∈occupied key,(Finset.univ.filter (fun i=>key i=I)).card)=k:=by
  classical
  calc
    _=∑ I∈occupied key,∑ i:Fin k,if key i=I then 1 else 0:=by
      apply Finset.sum_congr rfl;intro I _;simp [Finset.sum_boole]
    _=∑ i:Fin k,∑ I∈occupied key,if key i=I then 1 else 0:=Finset.sum_comm
    _=_:=by
      have member(i:Fin k):key i∈occupied key:=Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      simp [member]

theorem spatial_cell_space_per_level {k:ℕ}(key:Fin k→GridKey):
    (∑ I∈occupied key,spatialCellSpace k (neighborhoodSources 40 key I).card
      (Finset.univ.filter (fun i=>key i=I)).card)≤3*(k*k)+19686*k:=by
  classical
  let r:=fun I=>(neighborhoodSources 40 key I).card
  let c:=fun I=>(Finset.univ.filter (fun i=>key i=I)).card
  have num:(occupied key).card≤k:=by simpa [occupied] using (Finset.card_image_le (f:=key) (s:=Finset.univ))
  have ra:(∑ I∈occupied key,r I)≤k*6561:=total_neighborhood_lengths 40 key
  have co:(∑ I∈occupied key,c I)=k:=occupied_cell_widths key
  have ar:(∑ I∈occupied key,r I*c I)≤k*k:=retained_gram_entries_per_level key
  calc
    _=(occupied key).card*k+3*((∑ I∈occupied key,r I)+(∑ I∈occupied key,c I))+2*(∑ I∈occupied key,r I*c I):=by
      simp only [spatialCellSpace,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.mul_sum,Nat.mul_add,r,c]
    _≤k*k+3*(k*6561+k)+2*(k*k):=by rw [co];exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right k num)
        (Nat.mul_le_mul_left 3 (Nat.add_le_add_right ra k))) (Nat.mul_le_mul_left 2 ar)
    _=_:=by ring

theorem spatial_total_allocation (k T:ℕ)(key:ℕ→Fin k→GridKey):
    24*((T+1)*k)+2*(∑ h∈Finset.range (T+1),∑ I∈occupied (key h),spatialCellSpace k (neighborhoodSources 40 (key h) I).card
      (Finset.univ.filter (fun i=>key h i=I)).card)≤(T+1)*(6*(k*k)+39396*k):=by
  have bound:(∑ h∈Finset.range (T+1),∑ I∈occupied (key h),spatialCellSpace k (neighborhoodSources 40 (key h) I).card
          (Finset.univ.filter (fun i=>key h i=I)).card)≤(T+1)*(3*(k*k)+19686*k):=by
    calc
      _≤∑ _h∈Finset.range (T+1),(3*(k*k)+19686*k):=by apply Finset.sum_le_sum;intro h _;exact spatial_cell_space_per_level (key h)
      _=_:=by simp
  calc
    _≤24*((T+1)*k)+2*((T+1)*(3*(k*k)+19686*k)):=Nat.add_le_add_left (Nat.mul_le_mul_left 2 bound) _
    _=_:=by ring
end NLARootBatch.MomentConstruction
end
