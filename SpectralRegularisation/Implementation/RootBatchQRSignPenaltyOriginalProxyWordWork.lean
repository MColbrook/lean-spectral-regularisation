module

public import SpectralRegularisation.Implementation.RootBatchQRSignPenaltyReadSetupWork
public import SpectralRegularisation.Implementation.RootBatchQRSignObservedBasisBoundsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Proxy
open DeterministicSpectralRegularisation NLARootIndividualReference NLAFastL1RecordMemory NLAFFTClientCauchyDenseCanonicalData
theorem penalty_original_proxy_word (n:ℕ) (a:MachineState) (i j:Fin n) :
    proxySourceWord a n i j=physicalE n a i j:=by
  simp [proxySourceWord,physicalE,rawMatrix,NLAPolynomialDegree.readComplex,Nat.mul_comm]
end NLARootBatch.Proxy
end
