module

public import SpectralRegularisation.Implementation.RootAssemblyQRActualSortedFactorizationWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 70000
set_option maxHeartbeats 4000000
namespace NLARootMixedQR
open DeterministicSpectralRegularisation

theorem sorted_factorization_high_ports (left:Bool) {a f:MachineState} {t:ℕ}
    (run:execute (sortedFactorization left) t a=some f):
    ∀ (i : ℕ), 178217 ≤ i → f.indices i=a.indices i:=by
  apply execute_keeps_large_indices _ _ _ _ _ _ run
  cases left <;> unfold programIndexWritesBelow <;> decide +kernel
end NLARootMixedQR
end
