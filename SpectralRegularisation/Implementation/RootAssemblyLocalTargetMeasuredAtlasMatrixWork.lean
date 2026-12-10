module

public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetEstimatePublishedWork
public import SpectralRegularisation.Implementation.RootAssemblyRRowsFromDenseBanksWork
public import SpectralRegularisation.Implementation.RootAssemblyLocalTargetGenuineOriginalInputsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.LocalTarget
open Matrix DeterministicSpectralRegularisation NLARootBatch.MomentGeometry NLARootBatch.MomentConstruction
 NLARootBatch.TriangularPreparation NLALocalIterationMixedMomentContraction NLAFFTClientCauchyDenseCanonicalData
theorem actual_tail_matrix {n:ℕ}(d:ℕ)(R:CMatrix n):tailMatrix d n (extendR R)=subTail d R:=by
  ext i j
  have hi:=i.isLt
  have hj:=j.isLt
  simp [tailMatrix,extendR,subTail,lowSortedIndex,show d+i.val<n by omega,show d+j.val<n by omega]
theorem live_raw_matrix {n k:ℕ}(a b:MachineState)(s:ℕ)(same:b.indices s=a.indices s)
    (room:a.indices s+2*(n*k)≤a.indices 31)(pre:∀y,y<a.indices 31 → b.memory y=a.memory y):
    rawMatrix b.memory (b.indices s) n k=rawMatrix a.memory (a.indices s) n k:=by
  rw [same]
  ext i j
  have hi:=Nat.mul_le_mul_right k i.isLt
  rw [Nat.succ_mul] at hi
  have hj:=j.isLt
  apply read_below (a.indices 31) _ _ _ pre
  omega
end NLARootBatch.LocalTarget
end
