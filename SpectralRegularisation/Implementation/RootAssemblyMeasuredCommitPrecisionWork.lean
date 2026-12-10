module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork
public import SpectralRegularisation.Implementation.RootBatchPenaltyRadixWork
public import SpectralRegularisation.Implementation.FFTClientReferencePencilLogWork
public import SpectralRegularisation.Implementation.RootIndividualPhaseLevelClockWork

@[expose] public section
noncomputable section
namespace NLARootBatch.Gather
open NLARootLocalStagePotential NLARootIndividualReference NLARootBatch.Proxy
open NLAFFTClientReferenceScalarLog NLAFFTClientScalarLogBounds
theorem signed_precision_charges (p:Parameters):
    fieldBits p≤100*(p.L+1) ∧ degreeWeight p.n≤2*p.n*9^5*(p.L+1)^5:=by
  have n2:2*p.n≤2^p.L:=(Nat.le_pow_clog (by decide : 1<2) _).trans (Nat.pow_le_pow_right (by decide) (NLARootBatch.ReferencePrecision.level_floors p).2.1)
  have l2:1+p.L≤2^p.L:=by have:=p.L.lt_two_pow_self;omega
  have big:Nat.clog 2 (2*p.n*(1+p.L))≤p.L+p.L:=by
    apply Nat.clog_le_of_le_pow;rw [pow_add];exact Nat.mul_le_mul n2 l2
  have f4:4*p.n≤2^(p.L+1):=by rw [pow_succ];omega
  have lg:Nat.clog 2 (4*p.n)≤p.L+1:=Nat.clog_le_of_le_pow f4
  have n1:=p.order
  have lg2:Nat.clog 2 (p.n+2+2)≤p.L+1:=Nat.clog_le_of_le_pow ((by omega : p.n+2+2≤4*p.n).trans f4)
  refine ⟨?_,?_⟩
  · dsimp only [fieldBits,penaltyBits];omega
  · dsimp only [degreeWeight,logSize]
    calc _ ≤ (2*p.n)*(9*(p.L+1))^5:=by gcongr <;>omega
         _ = _:=by ring
end NLARootBatch.Gather
end
