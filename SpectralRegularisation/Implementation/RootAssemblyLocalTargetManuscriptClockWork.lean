module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetWholeQueryPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
theorem manuscript_query_clock (n k τ M r s:ℕ)(nPos:1≤n)(tail:k≤n)(rank:r≤M)(maxPos:1≤M)
    (terms:s=128*(τ+Nat.clog 2 (2*n)+20)):
    n*(singleTargetPrice (τ+14) k M s r+5)+24≤2029*n*((τ+14+1)*1681*(M*s)+1)^2:=by
  have data:s≤M*s:=by simpa using Nat.mul_le_mul_right s maxPos
  have log:=Nat.clog_mono_right 2 (show k+1≤2*n by omega)
  have order:1≤s:=by omega
  have bound:=whole_query_price (τ+14) k M s r rank maxPos order (by omega) (by omega)
  let m:=(τ+14+1)*1681*(M*s)+1
  change singleTargetPrice (τ+14) k M s r≤2000*m^2 at bound
  have mpos:0<m:=by dsimp [m];omega
  have sq:1≤m^2:=pow_pos mpos 2
  have ar:n≤n*m^2:=by simpa using Nat.mul_le_mul_left n sq
  have nm:=Nat.mul_le_mul_left n bound
  change n*(singleTargetPrice (τ+14) k M s r+5)+24≤2029*n*m^2
  rw [Nat.mul_add]
  rw [show n*(2000*m^2)=2000*(n*m^2) by ring] at nm
  rw [show 2029*n*m^2=2029*(n*m^2) by ring]
  omega
end NLARootBatch.LocalTarget
end
