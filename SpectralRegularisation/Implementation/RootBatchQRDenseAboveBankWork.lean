module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
namespace NLARootBatch.Packed
open Matrix DeterministicSpectralRegularisation NLARootMixedQR

theorem qr_dense_above_bank {N m B : ℕ} {a f : MachineState} {Q : Matrix (Fin N) (Fin m) ℂ} {R : Matrix (Fin m) (Fin m) ℂ}
    (prior : DenseFactors Q R a) (afterBank : B+8*N≤a.indices 178110)
    (qbase : f.indices 178110=a.indices 178110) (rbase : f.indices 178111=a.indices 178111) (cap : a.indices 31≤f.indices 31)
    (old : ∀ x,x<a.indices 31 → (x<B ∨ B+8*N≤x) → f.memory x=a.memory x) :
    DenseFactors Q R f:=by
  have order:=prior.separate
  have live:=prior.live
  have entry (p i j : ℕ) (ptr : f.indices p=a.indices p) (lo : B+8*N≤a.indices p)
      (hi : a.indices p+denseSize N≤a.indices 31) (ri : i<N) (cj : j<N) :
      bankEntry f p N j i=bankEntry a p N j i:=by
    have endval:=dense_cell_end cj ri
    unfold bankEntry;rw [ptr,old _ (by omega) (Or.inr (by omega)),old _ (by omega) (Or.inr (by omega))]
  refine ⟨prior.size,by rw [qbase,rbase];exact prior.separate,by rw [rbase];exact live.trans cap,?_,?_,?_⟩
  · intro i j;rw [entry _ _ _ qbase afterBank (by omega) i.isLt (j.isLt.trans_le prior.size)];exact prior.columns i j
  · intro i j;rw [entry _ _ _ rbase (by omega) live (i.isLt.trans_le prior.size) (j.isLt.trans_le prior.size)];exact prior.triangular i j
  · intro i j hj;rw [entry _ _ _ rbase (by omega) live i.isLt j.isLt];exact prior.lower i j hj
end NLARootBatch.Packed
end
