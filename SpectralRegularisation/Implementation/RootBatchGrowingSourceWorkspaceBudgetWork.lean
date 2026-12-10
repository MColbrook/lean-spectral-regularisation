module

public import SpectralRegularisation.Implementation.RootBatchGrowingSmallCoreWorkspaceWork
public import SpectralRegularisation.Implementation.RootBatchFreshPencilReferencePortsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FactoredPerturbation
open NLALocalIterationLowNumeratorInitializationProgram
def logFactorFront (F n h:ℕ):ℕ:=
  adjointEnd (F+2+4*n+2*h+2*h^2+6*n*h) h n+2*arenaWords n h
def growingSourceFront (F n h r l:ℕ):ℕ:=adjointEnd (logFactorFront F n h) l h+2*r*h+2*r*l
theorem growing_source_front_bound (F n h r l:ℕ) (hn:h≤n) (rh:r≤h) (lh:l≤h):
    growingSourceFront F n h r l≤F+500*(n+1)*(h+1):=by
  have lprod:l*h≤h*h:=Nat.mul_le_mul_right _ lh
  have rprod:r*h≤h*h:=Nat.mul_le_mul_right _ rh
  have rl:r*l≤h*h:=Nat.mul_le_mul rh lh
  have hprod:h*h≤n*h:=Nat.mul_le_mul_right _ hn
  unfold growingSourceFront logFactorFront adjointEnd adjointDest arenaWords
  nlinarith only [lprod,rprod,rl,hprod,lh, Nat.zero_le n,Nat.zero_le h,Nat.zero_le (n*h)]
end NLARootBatch.FactoredPerturbation
end
