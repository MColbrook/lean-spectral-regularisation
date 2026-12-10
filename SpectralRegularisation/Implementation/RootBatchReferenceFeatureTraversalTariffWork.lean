module

public import SpectralRegularisation.Implementation.RootBatchReferenceFirstDegreeMassWork
public import SpectralRegularisation.Implementation.RootBatchReferenceFillFeatureSlabWork
public import SpectralRegularisation.Implementation.RootBatchReferenceLevelRangeExistenceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 23000
namespace NLARootBatch.MomentGeometry
open DeterministicSpectralRegularisation NLARootBatch.MomentConstruction

def featureLevelFee (k top r s:ℕ):ℕ:=k*(r*(14*s+11*Nat.clog 2 (k+1)+76)+136+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1))+9

theorem feature_level_tariff {k h:ℕ} (x:Fin k→ℂ) (top r s:ℕ)
    (ranges:∀ j:Fin k,FirstCellRank x h j → ∃ l u,LocatedRange x h (sortedRankCell x h j) l u):
    (∑j∈Finset.range k,(featureRankBill x top r s h j+2))+9≤featureLevelFee k top r s:=by
  classical
  let C:=r*(14*s+11*Nat.clog 2 (k+1)+76)
  let D:=136+11*Nat.clog 2 (top+1)+11*Nat.clog 2 (k+1)
  have term(j:Fin k):featureRankBill x top r s h j.val+2=occupiedDegree x h j*C+D:=by
    have eta:(⟨j.val,j.isLt⟩:Fin k)=j:=rfl
    simp only [featureRankBill,dif_pos j.isLt,eta,featureRankPrice,C,D,Nat.mul_assoc];ring
  have weighted:=Nat.mul_le_mul_right C (first_degree_mass x ranges)
  have total:(∑ j:Fin k,occupiedDegree x h j*C)≤k*C:=by simpa only [Finset.sum_mul] using weighted
  rw [←Fin.sum_univ_eq_sum_range (fun j=>featureRankBill x top r s h j+2)]
  simp_rw [term,Finset.sum_add_distrib]
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ k*C+k*D+9 := Nat.add_le_add_right (Nat.add_le_add_right total (k*D)) 9
    _ = _ := by unfold C D featureLevelFee;ring

theorem feature_full_tariff {n d p floor top start levels r s B E:ℕ} {side:Bool} {x:Fin (n-d)→ℂ}
    {U:Fin (n-d)→Fin r→ℂ} {R:ℕ→ℕ→ℂ} {a:MachineState}
    (book:@FeatureSnapshot n d p floor top start levels r s B E side x U R a)
    (rad:∀ i,‖x i‖≤2) (front:a.indices 31=E):
    (∑h∈Finset.range levels,((∑j∈Finset.range (n-d),(featureRankBill x top r s h j+2))+9))+1≤levels*featureLevelFee (n-d) top r s+1:=by
  have each(h:ℕ)(inside:h∈Finset.range levels): (∑ j∈Finset.range (n-d),(featureRankBill x top r s h j+2))+9≤featureLevelFee (n-d) top r s:=by
    have hl:=Finset.mem_range.mp inside
    let g:MachineState:={a with indices:=Function.update a.indices 190345 h, registers:=Function.update a.registers 190368 ((2:ℝ)^h)}
    have ready:SpatialLevelReady x h start g:=⟨by simpa [g] using book.input.dimension,by simp [g],
      by simpa [g] using book.stride,by simpa [g] using book.base,by simpa [g] using book.depth,
      by simpa [g] using book.leaves,by simp [g],by simpa [g,front] using (book.levelsFit h hl).trans book.room,book.tables h hl⟩
    exact feature_level_tariff x top r s (fun j _=>level_range_exists ready rad (sortedRankCell x h j))
  have sum:=Finset.sum_le_sum each
  simpa using Nat.add_le_add_right sum 1
end NLARootBatch.MomentGeometry
end
