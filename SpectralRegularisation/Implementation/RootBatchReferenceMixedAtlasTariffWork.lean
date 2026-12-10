module

public import SpectralRegularisation.Implementation.RootBatchReferenceCompleteMixedAtlasLayoutWork
public import SpectralRegularisation.Implementation.RootBatchReferenceWholeTaylorTariffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
def extraNearPrice (T k q:ℕ):ℕ:=(T+1)*(q*(6561*k*(58+11*Nat.clog 2 (k+1))+8*k)+8*k)
theorem mixed_atlas_tariff {k T top q:ℕ}(x:Fin k→ℂ)
    (ranges:∀h,h≤T → ∀i:Fin k,FirstCellRank x h i → ∃l u,LocatedRange x h (sortedRankCell x h i) l u):
    (∑h∈Finset.range (T+1),((∑j∈Finset.range k,(atlasGeometryBill x T top q h j+nearAtlasBill x q h j+2))+9))+1≤
      ((T+1)*((T+1)*(6561*k*ticketRowRate k top q+10*k)+k*(99*Nat.clog 2 (top+1)+252)+9)+1)+extraNearPrice T k q:=by
  classical
  let N:=58+11*Nat.clog 2 (k+1)
  have each(h:ℕ)(hl:h≤T):(∑j∈Finset.range k,nearAtlasBill x q h j)≤q*(6561*k*N+8*k)+8*k:=by
    rw [←Fin.sum_univ_eq_sum_range]
    calc
      _=∑j:Fin k,(q*(neighborhoodDegree x h j*N+8)+8):=by
        apply Finset.sum_congr rfl;intro j _;simp only [nearAtlasBill,dif_pos j.isLt,N]
      _=q*((∑j:Fin k,neighborhoodDegree x h j)*N+8*k)+8*k:=by
        simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm]
      _≤_:=Nat.add_le_add_right (Nat.mul_le_mul_left q (Nat.add_le_add_right
        (Nat.mul_le_mul_right N (occupied_neighborhood_mass x (ranges h hl))) _)) _
  have extra:(∑h∈Finset.range (T+1),∑j∈Finset.range k,nearAtlasBill x q h j)≤extraNearPrice T k q:=by
    calc
      _≤∑ _h∈Finset.range (T+1),(q*(6561*k*N+8*k)+8*k):=by
        apply Finset.sum_le_sum;intro h mem;exact each h (by have:=Finset.mem_range.mp mem;omega)
      _=_:=by simp [extraNearPrice,N]
  have split(h j:ℕ):atlasGeometryBill x T top q h j+nearAtlasBill x q h j+2=
      (atlasGeometryBill x T top q h j+2)+nearAtlasBill x q h j:=by omega
  have per(h:ℕ):(∑j∈Finset.range k,(atlasGeometryBill x T top q h j+nearAtlasBill x q h j+2))+9=
      ((∑j∈Finset.range k,(atlasGeometryBill x T top q h j+2))+9)+(∑j∈Finset.range k,nearAtlasBill x q h j):=by
    simp only [split,Finset.sum_add_distrib];omega
  simp only [per,Finset.sum_add_distrib]
  have earlier:=full_atlas_tariff (top:=top) (q:=q) x ranges
  simp only [Finset.sum_add_distrib] at earlier
  omega
end NLARootBatch.MomentGeometry
end
