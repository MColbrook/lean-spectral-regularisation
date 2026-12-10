module

public import SpectralRegularisation.Implementation.RootBatchReferenceNeighborhoodScanWork
public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators

def integerRectanglePrice (k rows cols:ℕ):ℕ:=rows*(cols*(55+22*Nat.clog 2 k)+7)+13

/-- Sum the actual binary label decoding and planar copying tariff for the occupied cells at one level. -/
theorem rectangle_tariff_one_level {k:ℕ} (key:Fin k→GridKey):
    (∑ I∈occupied key,integerRectanglePrice k (neighborhoodSources 40 key I).card
      (Finset.univ.filter (fun j=>key j=I)).card)≤k*k*(55+22*Nat.clog 2 k)+45940*k:=by
  classical
  let r:=fun I=> (neighborhoodSources 40 key I).card
  let c:=fun I=> (Finset.univ.filter (fun j=>key j=I)).card
  let z:=55+22*Nat.clog 2 k
  have cells:(occupied key).card≤k:=by simpa [occupied] using (Finset.card_image_le (f:=key) (s:=Finset.univ))
  have area:(∑ I∈occupied key,r I*c I)≤k*k:=retained_gram_entries_per_level key
  have rows:(∑ I∈occupied key,r I)≤k*6561:=total_neighborhood_lengths 40 key
  have term (I:GridKey):integerRectanglePrice k (r I) (c I)=r I*c I*z+r I*7+13:=by unfold integerRectanglePrice z;ring
  calc
    _=(∑ I∈occupied key,(r I*c I*z+r I*7+13)):=Finset.sum_congr rfl (fun I _=>term I)
    _=(∑ I∈occupied key,r I*c I)*z+(∑ I∈occupied key,r I)*7+(occupied key).card*13:=by
      simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_mul]
    _≤k*k*z+(k*6561)*7+k*13:=Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right z area) (Nat.mul_le_mul_right 7 rows)) (Nat.mul_le_mul_right 13 cells)
    _=_:=by dsimp [z];ring

theorem rectangle_tariff_all_levels {k:ℕ} (key:ℕ→Fin k→GridKey)(T:ℕ):
    (∑ h∈Finset.range (T+1),∑ I∈occupied (key h),integerRectanglePrice k (neighborhoodSources 40 (key h) I).card
      (Finset.univ.filter (fun j=>key h j=I)).card)≤(T+1)*(k*k*(55+22*Nat.clog 2 k)+45940*k):=by
  calc
    _≤∑ _h∈Finset.range (T+1),(k*k*(55+22*Nat.clog 2 k)+45940*k):=by
      apply Finset.sum_le_sum;intro h _;exact rectangle_tariff_one_level (key h)
    _=_:=by simp
end NLARootBatch.MomentConstruction
end
