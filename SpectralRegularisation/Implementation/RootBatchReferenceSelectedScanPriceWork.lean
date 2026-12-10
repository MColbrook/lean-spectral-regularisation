module

public import SpectralRegularisation.Implementation.RootBatchFrozenSelectedPanelWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

theorem selected_scan_price_from_rows {n m w C:ℕ} (rows:ℕ→PaperRow n)
    (price:∀ i:Fin m,(rows i.val).cost w≤C):
    rowCostPrefix rows w m≤m*(C+2):=by
  unfold rowCostPrefix
  calc
    _≤∑ _i∈Finset.range m,(C+2):=by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.add_le_add_right (price ⟨i,Finset.mem_range.mp hi⟩) 2
    _=m*(C+2):=by simp

end NLARootBatch.Packed
end
