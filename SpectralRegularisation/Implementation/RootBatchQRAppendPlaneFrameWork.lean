module

public import SpectralRegularisation.Implementation.RootBatchQRAppendActualPlaneWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1150000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLABalancedRecoveryStageSequence NLARealRegisterFrames
theorem qr_append_high {a f : MachineState} {t : ℕ} (adj imag : Bool) (run : execute (qrAppendPlane adj imag) t a=some f) :
    f.indices 31=a.indices 31 ∧ (∀ k,178100≤k → f.indices k=a.indices k) ∧ ∀ k,178100≤k → f.registers k=a.registers k:=by
  refine ⟨?_,?_,?_⟩
  · apply execute_keeps_index _ _ _ _ _ _ run
    cases adj <;> cases imag <;> unfold programKeepsIndex <;> decide +kernel
  · apply execute_keeps_large_indices _ _ _ _ _ _ run
    cases adj <;> cases imag <;> unfold programIndexWritesBelow <;> decide +kernel
  · apply execute_keeps_large_reals _ _ _ _ _ _ run
    cases adj <;> cases imag <;> unfold programRealWritesBelow <;> decide +kernel
theorem plane_resident_words {adj : Bool} {bits N j : ℕ} {H : ℤ} {M : ℕ→ℕ→ℤ} {extra active : ℕ} {a f : ℕ→ℝ}
    (old : planeResident adj bits N j H M extra active a)
    (ex : ∀ i<j,f (extra+i)=a (extra+i)) (act : ∀ i<N,f (active+i)=a (active+i)) :
    planeResident adj bits N j H M extra active f:=by
  cases adj
  · exact ⟨fun i hi=>(ex i hi).trans (old.columns i hi),fun i hi=>(act i hi).trans (old.biases i hi)⟩
  · exact ⟨fun i hi=>(act i hi).trans (old.columns i hi),fun i hi=>(ex i hi).trans (old.biases i hi)⟩
end NLARootBatch.Packed
end
