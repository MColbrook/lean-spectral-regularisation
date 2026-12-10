module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetFullBlockWork

@[expose] public section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
/-- One paid decode per ordered pair of candidate blocks is absorbed by its square
Taylor block whenever at least one low source column is present. -/
theorem block_decode_price (blocks q logarithm:ℕ) (pos:1≤blocks) (rank:1≤q) (log:logarithm≤q) :
    (blocks+1)^2*(logarithm+q^2+1) ≤ 12*(blocks*q+1)^2 := by
  have qsq:q≤q^2:=by simpa only [pow_two,one_mul] using Nat.mul_le_mul_right q rank
  have qCap:q≤blocks*q:=by simpa only [one_mul] using Nat.mul_le_mul_right q pos
  have base:(blocks+1)*q≤2*(blocks*q+1):=by rw [Nat.add_mul,one_mul];omega
  calc
    (blocks+1)^2*(logarithm+q^2+1) ≤ (blocks+1)^2*(3*q^2) :=
      Nat.mul_le_mul_left _ (by omega)
    _ = 3*((blocks+1)*q)^2 := by ring
    _ ≤ 3*(2*(blocks*q+1))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 2)
    _ = 12*(blocks*q+1)^2 := by ring

theorem target_decode_le_width (n d rank s tau:ℕ) (n0:1≤n) (r0:1≤rank)
    (precision:s=128*(tau+Nat.clog 2 (2*n)+20)) : Nat.clog 2 (n-d+1)≤rank*s := by
  have a:=Nat.clog_mono_right 2 (show n-d+1≤2*n by omega)
  have b:s≤rank*s:=by simpa only [one_mul] using Nat.mul_le_mul_right s r0
  omega
end NLARootBatch.LocalTarget
