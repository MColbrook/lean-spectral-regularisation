module

public import SpectralRegularisation.Implementation.RootBatchReferenceFullAtlasLayoutWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
theorem full_atlas_tariff {k T top q:ℕ}(x:Fin k → ℂ)(ranges:∀h,h≤T → ∀i:Fin k,FirstCellRank x h i → ∃l u,LocatedRange x h (sortedRankCell x h i) l u):
    (∑h∈Finset.range (T+1),((∑j∈Finset.range k,(atlasGeometryBill x T top q h j+2))+9))+1≤
      (T+1)*((T+1)*(6561*k*ticketRowRate k top q+10*k)+k*(99*Nat.clog 2 (top+1)+252)+9)+1:=by
  classical
  let rate:=ticketRowRate k top q
  let fixedFee:=99*Nat.clog 2 (top+1)+252
  have one(h:ℕ)(hl:h≤T):(∑j∈Finset.range k,(atlasGeometryBill x T top q h j+2))≤(T+1)*(6561*k*rate+10*k)+k*fixedFee:=by
    rw [←Fin.sum_univ_eq_sum_range]
    calc
      _=∑j:Fin k,((T+1-h)*(neighborhoodDegree x h j*rate+10)+fixedFee):=by
        apply Finset.sum_congr rfl
        intro j _
        simp only [atlasGeometryBill,dif_pos j.isLt,rate,fixedFee];ring
      _=(T+1-h)*((∑j:Fin k,neighborhoodDegree x h j)*rate+10*k)+k*fixedFee:=by
        simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm]
      _≤_:=by
        have mass:=occupied_neighborhood_mass x (ranges h hl)
        exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_right rate mass) _)) _
  apply Nat.add_le_add_right
  calc
    _≤∑ _h∈Finset.range (T+1),((T+1)*(6561*k*rate+10*k)+k*fixedFee+9):=by
      apply Finset.sum_le_sum;intro h hit;exact Nat.add_le_add_right (one h (by have:=Finset.mem_range.mp hit;omega)) _
    _=_:=by simp [rate,fixedFee]
end NLARootBatch.MomentGeometry
end
