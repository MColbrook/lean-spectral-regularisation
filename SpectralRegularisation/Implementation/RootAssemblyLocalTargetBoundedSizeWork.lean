module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetExecutedQuerySpaceWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetZeroSourceSpaceWork
public import SpectralRegularisation.Implementation.RootBatchReferenceTrimmedAtlasEndBoundWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentEmbed
def measuredSourceAllocation (n k T s M:ℕ):ℕ:=
  let m:=queryWidth T M s
  52*(atlasWorkUnits T k (M*s))^2+2*targetStorageAdded n T m+4*(n*(m+1))+4*(n*((m+1)*(m+1)))+8*n
theorem atlas_units_mono {T k s u v:ℕ}(le:u≤v):atlasWorkUnits T k (u*s)≤atlasWorkUnits T k (v*s):=by
  unfold atlasWorkUnits
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) 1)
theorem positive_full_allocation {n k T s M r l initial right left final:ℕ}(rr:r≤M)(lr:l≤M):
    let m:=queryWidth T M s
    right ≤ initial+26*(atlasWorkUnits T k (r*s))^2+targetStorageAdded n T m →
    left≤right+26*(atlasWorkUnits T k (l*s))^2+targetStorageAdded n T m →
    final=expandedEnd (expandedEnd left n m) n m →
    final ≤ initial+measuredSourceAllocation n k T s M:=by
  intro m rsize lsize last
  have rcap:=Nat.pow_le_pow_left (atlas_units_mono (T:=T) (k:=k) (s:=s) rr) 2
  have lcap:=Nat.pow_le_pow_left (atlas_units_mono (T:=T) (k:=k) (s:=s) lr) 2
  change final ≤ initial+(52*(atlasWorkUnits T k (M*s))^2+2*targetStorageAdded n T m+4*(n*(m+1))+4*(n*((m+1)*(m+1)))+8*n)
  rw [last];unfold expandedEnd expandedGBase;omega
theorem zero_full_allocation(n k T s initial:ℕ):
    expandedEnd (expandedEnd (initial+8*n) n 1) n 1 ≤ initial+measuredSourceAllocation n k T s 0:=by
  unfold measuredSourceAllocation queryWidth expandedEnd expandedGBase
  simp only [Nat.zero_mul,Nat.mul_zero,Nat.zero_add]
  omega
end NLARootBatch.LocalTarget
end
