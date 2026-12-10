module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetPhysicalWorkspaceDigitsWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetLeftAtlasAddressWork

@[expose] public section
noncomputable section
namespace NLARootBatch.LocalTarget
open NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
theorem allocation_after_true_count (n k T s M compacted moment counted anchor:ℕ)(kn:k≤n)
    (start:compacted≤anchor+1500*(n+1)^3)
    (alloc:moment≤compacted+400*(n+1)^2+measuredSourceAllocation n k T s M)
    (scan:counted=moment+136*n+8*(queryWidth T M s+1)+4):
    let U:=(T+1)*(n+1)*(M+1)*(s+1)
    counted+1≤2*(anchor+50000000*U^3+1):=by
  intro U
  have dimension:n+1≤U:=by
    calc n+1 = 1*(n+1)*1*1:=by ring
         _ ≤ (T+1)*(n+1)*(M+1)*(s+1):=by gcongr <;> omega
  have factors:(T+1)*M*s≤U:=by
    calc (T+1)*M*s = (T+1)*1*M*s:=by ring
         _≤(T+1)*(n+1)*(M+1)*(s+1):=by gcongr <;> omega
  have width:queryWidth T M s≤1681*U+1:=by
    have eq:queryWidth T M s=1681*((T+1)*M*s)+1:=by unfold queryWidth;ring
    rw [eq];omega
  have cubic:=Nat.pow_le_pow_left dimension 3
  have U1:1≤U:=by omega
  have large:U≤U^3:=by simpa only [pow_one] using Nat.pow_le_pow_right U1 (show 1≤3 by decide)
  have scalar:=measured_workspace_polynomial n k T s M kn
  change 400*(n+1)^2+measuredSourceAllocation n k T s M≤50000000*U^3 at scalar
  omega

theorem actual_counted_workspace_digits (n k M L c compacted moment counted anchor:ℕ)
    (kn:k≤n)(mn:M≤n)(hn:Nat.clog 2 (2*n)≤L)(anchorLog:Nat.clog 2 (anchor+1)≤c*(L+1)):
    let τ:=spatialCutoff n
    let T:=τ+14
    let s:=taylorDepth τ n
    compacted≤anchor+1500*(n+1)^3 →
    moment≤compacted+400*(n+1)^2+measuredSourceAllocation n k T s M →
    counted=moment+136*n+8*(queryWidth T M s+1)+4 →
    Nat.clog 2 (counted+1)≤(c+82)*(L+1):=by
  intro τ T s compact alloc count
  let U:=(T+1)*(n+1)*(M+1)*(s+1)
  have base:=physical_workspace_digits anchor n M L c mn hn anchorLog
  have size:=allocation_after_true_count n k T s M compacted moment counted anchor kn compact alloc count
  change counted+1≤2*(anchor+50000000*U^3+1) at size
  change Nat.clog 2 (anchor+50000000*U^3+1)≤(c+81)*(L+1) at base
  have val:=Nat.le_pow_clog (by decide:1<2) (anchor+50000000*U^3+1)
  have twice:counted+1≤2^(Nat.clog 2 (anchor+50000000*U^3+1)+1):=by rw [pow_succ];omega
  have ans:=Nat.clog_le_of_le_pow twice
  nlinarith only [base,ans,Nat.zero_le L]
end NLARootBatch.LocalTarget
end
