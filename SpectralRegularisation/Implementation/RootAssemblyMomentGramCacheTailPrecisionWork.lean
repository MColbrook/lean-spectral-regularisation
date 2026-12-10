module

public import SpectralRegularisation.Implementation.RootBatchMomentPackedPrecisionWork
public import SpectralRegularisation.Implementation.RootAssemblyMomentGramCacheLowIdentityWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open NLARootBatch.Packed

theorem embedded_tail_precision {n d:ℕ} (n2:2≤n) (p:ℕ):
    let m:=tailOrder (n-d)
    2≤m ∧ m≤n ∧ 1≤momentPackingBits n p ∧ (2*m)^4≤2^(momentPackingBits n p) ∧
      16*rowTolerance m (momentPackingBits n p)≤((2:ℝ)^p)⁻¹:=by
  intro m
  have m2:2≤m:=by dsimp [m,tailOrder];omega
  have mn:m≤n:=by dsimp [m,tailOrder];omega
  have small:2*m≤2*n:=by omega
  refine ⟨m2,mn,by unfold momentPackingBits;omega,(Nat.pow_le_pow_left small 4).trans (moment_packing_budget n p),?_⟩
  apply packed_tolerance_inverse m (momentPackingBits n p) p (Nat.clog 2 (2*n)) (by omega)
  · exact (by omega : m≤2*n).trans (Nat.le_pow_clog (by decide) _)
  · unfold momentPackingBits;omega
end NLARootBatch.MomentConstruction
end
