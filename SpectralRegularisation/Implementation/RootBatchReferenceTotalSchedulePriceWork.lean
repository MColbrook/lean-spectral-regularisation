module

public import SpectralRegularisation.Implementation.RootBatchReferenceFillCoarseScheduleWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators
theorem total_coarse_schedule_price {k T top:ℕ} (x:Fin k→ℂ)
    (ranges:∀h,h≤T → ∀j:Fin k,FirstCellRank x h j → ∃l u,LocatedRange x h (sortedRankCell x h j) l u):
    (∑h∈Finset.range (T+1),((∑j∈Finset.range k,(scheduleRankBill x T top h j+2))+9))+1≤
      (T+1)*((T+1)*(6561*k*(38*Nat.clog 2 (k+1)+133)+10*k)+
        k*(120+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1))+9)+1:=by
  classical
  let A:=38*Nat.clog 2 (k+1)+133
  let C:=120+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1)
  have one(h:ℕ)(hl:h≤T):
      (∑j∈Finset.range k,(scheduleRankBill x T top h j+2))≤(T+1)*(6561*k*A+10*k)+k*C:=by
    rw [←Fin.sum_univ_eq_sum_range]
    calc
      _=∑j:Fin k,((T+1-h)*(neighborhoodDegree x h j*A+10)+C):=by
        apply Finset.sum_congr rfl
        intro j _
        simp only [scheduleRankBill,dif_pos j.isLt,scheduleRankFee,A,C]
        ring
      _=(T+1-h)*((∑j:Fin k,neighborhoodDegree x h j)*A+10*k)+k*C:=by
        simp [Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Nat.mul_add,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc]
      _≤_:=by
        have mass:=occupied_neighborhood_mass x (ranges h hl)
        exact Nat.add_le_add_right (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.add_le_add_right (Nat.mul_le_mul_right A mass) _)) _
  apply Nat.add_le_add_right
  calc
    _≤∑ _h∈Finset.range (T+1),((T+1)*(6561*k*A+10*k)+k*C+9):=by
      apply Finset.sum_le_sum
      intro h high
      exact Nat.add_le_add_right (one h (by have:=Finset.mem_range.mp high;omega)) _
    _=_:=by simp [A,C]
end NLARootBatch.MomentGeometry
end
