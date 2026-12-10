module

public import SpectralRegularisation.Implementation.RootBatchReferenceInitialAnchorPolynomialWork

@[expose] public section
noncomputable section
namespace NLARootBatch.MomentGeometry

theorem candidate_frontier_after_anchor {q w n L anchor F:ℕ} (L1:1≤L)
    (bound:anchor≤(853500+3*w*q^2)*(n+1)^3*(L+1))
    (current:F≤anchor+1500*(n+1)^3):
    F ≤ (2*(853500+3*w*q^2)+1500)*(n+1)^3*L^8:=by
  let A:=853500+3*w*q^2
  let N:=(n+1)^3
  change anchor≤A*N*(L+1) at bound
  change F≤anchor+1500*N at current
  have P:L≤L^8:=by simpa only [pow_one] using Nat.pow_le_pow_right (n:=L) (by omega) (show 1≤8 by decide)
  have two:L+1≤2*(L^8):=by omega
  have N0:1500*N≤1500*N*(L^8):=Nat.le_mul_of_pos_right _ (by have:=one_le_pow₀ L1 (n:=8);omega)
  calc
    F ≤ A*N*(L+1)+1500*N := by omega
    _ ≤ A*N*(2*(L^8))+1500*N*(L^8) := Nat.add_le_add (Nat.mul_le_mul_left _ two) N0
    _ = _ := by dsimp [A,N];ring
end NLARootBatch.MomentGeometry
end
