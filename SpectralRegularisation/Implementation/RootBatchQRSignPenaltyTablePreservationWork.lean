module

public import SpectralRegularisation.Implementation.RootBatchQRSignFramePhaseCacheWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLARootBatch.Proxy
theorem StoredPenaltyPlanes.transport {n bits:ℕ} {H:ℤ} {M:Bool→ℕ→ℕ→ℤ} {a f:MachineState}
    (p:StoredPenaltyPlanes n bits H M a) (front:a.indices 31≤f.indices 31)
    (old:∀ x,x<a.indices 31 → f.memory x=a.memory x)
    (ix:∀ k,k∈[130800,131161,131162,131163,131164,131165] → f.indices k=a.indices k)
    (reals:∀ k,k∈[131160,131161,131162] → f.registers k=a.registers k):
    StoredPenaltyPlanes n bits H M f:=by
  have cols (s:Bool): f.indices (colSlot s)=a.indices (colSlot s):=ix _ (by cases s <;> decide)
  have bs (s:Bool): f.indices (biasSlot s)=a.indices (biasSlot s):=ix _ (by cases s <;> decide)
  exact ⟨(ix 130800 (by decide)).trans p.dim,(ix 131161 (by decide)).trans p.kb,(reals 131160 (by decide)).trans p.bias,
    (reals 131161 (by decide)).trans p.radix,(reals 131162 (by decide)).trans p.width,
    fun s=>by rw [cols,bs];exact (p.tables s).transport _ (p.cols s) (p.biases s) old,
    fun s=>by rw [cols];exact (p.cols s).trans front,fun s=>by rw [bs];exact (p.biases s).trans front⟩
end NLARootBatch.Packed
end
