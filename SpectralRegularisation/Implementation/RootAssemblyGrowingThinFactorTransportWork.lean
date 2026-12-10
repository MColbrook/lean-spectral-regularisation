module

public import SpectralRegularisation.Implementation.RootAssemblyGrowingNamedFactorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.FactoredPerturbation
open Matrix DeterministicSpectralRegularisation NLAFFTClientCauchyDenseCanonicalData NLALocalIterationLowNumeratorFactorization
open scoped Matrix.Norms.L2Operator
theorem ThinFactor.transport {n k r u c:ℕ} {M:Matrix (Fin n) (Fin k) ℂ} {s f:MachineState}
    (h:ThinFactor M r u c s) (growth:s.indices 31≤f.indices 31) (mem:∀ a,a<s.indices 31 → f.memory a=s.memory a):
    ThinFactor M r u c f:=by
  obtain ⟨qs,hs,rank,fac,gram,window,bound⟩:=h
  have q:rawMatrix f.memory u n r=rawMatrix s.memory u n r:=
    NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem (by simpa [Nat.mul_assoc] using qs)
  have co:rawMatrix f.memory c r k=rawMatrix s.memory c r k:=
    NLAFFTClientStoredCandidateMatrixPrefix.rawMatrix_prefix _ _ _ _ _ _ mem hs
  refine ⟨qs.trans growth,hs.trans growth,rank,?_,?_,?_,?_⟩
  · rwa [q,co]
  · rwa [q]
  · rwa [q]
  · rwa [q]
end NLARootBatch.FactoredPerturbation
end
