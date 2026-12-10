module

public import SpectralRegularisation.Implementation.RootSeedClipKrylovExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedClipKrylov
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem Output.basis_isUnit {s f : MachineState} (h : Output s f) (heta : 0 < s.registers 88)
    (hH : NLARootSeedKrylov.upperHessenberg
      (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory)) :
    IsUnit (NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 16) f.memory) :=by
  rw [h.basis]
  exact NLARootSeedClipping.clipped_krylov_isUnit _ _ heta hH

theorem Output.clipping_error {s f : MachineState} (h : Output s f) (heta : 0 ≤ s.registers 88) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory-
      NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory‖ ≤ 2*s.registers 88 :=by
  rw [h.hmatrix]
  exact NLARootSeedClipping.clippedH_correction_norm_le _ _ heta

theorem Output.clipped_norm {s f : MachineState} (h : Output s f) (heta : 0 ≤ s.registers 88)
    (hSmall : s.registers 88 ≤ 1/128)
    (hH : ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) s.memory‖ ≤ (100:ℝ)/99) :
    ‖NLARootSeedKrylovWordBridge.matrixWords (s.indices 0) (s.indices 15) f.memory‖ < 2 :=by
  rw [h.hmatrix]
  exact NLARootSeedClipping.clippedH_norm_lt_two _ _ heta hSmall hH

end NLARootSeedClipKrylov
end
