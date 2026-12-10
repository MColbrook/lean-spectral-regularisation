module

public import SpectralRegularisation.Implementation.RootBatchFrozenTargetOutputWork
public import SpectralRegularisation.Implementation.RootBatchReferenceColumnErrorWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace NLARootBatch.Packed

/-- Convert the normalized direction bound to the component range of the
final packed multiply using the lower singular bound supplied by mixed QR. -/
theorem triangular_coordinate_norm {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (u : E) (applied original : F) (well : (3/4:ℝ)*‖u‖≤‖applied‖)
    (scale : ‖original‖≤2) (resid : ‖applied-original‖≤1/8) : ‖u‖≤3 :=by
  have triangle:=norm_add_le (applied-original) original
  rw [sub_add_cancel] at triangle
  linarith only [well,scale,resid,triangle]
end NLARootBatch.Packed
end
