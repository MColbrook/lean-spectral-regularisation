module

public import SpectralRegularisation.Implementation.RootAssemblyMomentAllCellGatherTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.MomentGeometry
open scoped BigOperators

/-- Only the first sorted rank of each occupied key pays its rectangle's cost. -/
theorem charge_distinct_cells {k:ℕ}(key:Fin k→GridKey)(owners:Finset (Fin k))(fee:GridKey→ℕ)
    (unique:Set.InjOn key (owners:Set (Fin k))):
    (∑j∈owners,fee (key j))≤∑I∈occupied key,fee I:=by
  classical
  have sub:owners.image key⊆occupied key:=by
    intro x hx;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
  calc
    _=∑I∈owners.image key,fee I:=(Finset.sum_image unique).symm
    _≤_:=Finset.sum_le_sum_of_subset sub

theorem charge_first_rectangle_cells {k:ℕ}(key:Fin k→GridKey)(owners:Finset (Fin k))
    (unique:Set.InjOn key (owners:Set (Fin k))):
    (∑j∈owners,integerRectanglePrice k (neighborhoodSources 40 key (key j)).card
      (Finset.univ.filter (fun t=>key t=key j)).card)≤k*k*(55+22*Nat.clog 2 k)+45940*k:=
  (charge_distinct_cells key owners (fun I=>integerRectanglePrice k (neighborhoodSources 40 key I).card
    (Finset.univ.filter (fun t=>key t=I)).card) unique).trans (rectangle_tariff_one_level key)
end NLARootBatch.MomentConstruction
end
