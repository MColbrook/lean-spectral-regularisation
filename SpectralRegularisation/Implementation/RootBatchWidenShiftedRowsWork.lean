module

public import SpectralRegularisation.Implementation.RootBatchWidenPackedIndexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentEmbed
theorem packed_first (w k:ℕ)(lt:k<w)(v:ℕ→ℕ→ℂ):packedValue w v k=v 0 k:=by simpa using packed_at w 0 k lt v
theorem packed_advance (w j:ℕ)(pos:0<w)(v:ℕ→ℕ→ℂ):packedValue w (fun i=>v (i+1)) j=packedValue w v (w+j):=by
  let i:=j/w
  let k:=j%w
  have rem:k<w:=Nat.mod_lt _ pos
  have split:i*w+k=j:=by simpa [i,k,Nat.mul_comm] using Nat.div_add_mod j w
  have h0:=packed_at w i k rem (fun i=>v (i+1))
  have h1:=packed_at w (i+1) k rem v
  rw [split] at h0
  rw [show (i+1)*w+k=w+j by rw [←split];ring] at h1
  exact h0.trans h1.symm
end NLARootBatch.MomentEmbed
end
