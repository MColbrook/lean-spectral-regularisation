module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankGeometryWork
public import SpectralRegularisation.Implementation.RootAssemblyQRPrefixCertificateWork
public import SpectralRegularisation.Implementation.RootBatchQRTableFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed

def bankEntry (s:MachineState) (p n col row:ℕ):ℂ:=
  ⟨s.memory (s.indices p+denseOffset n col row),s.memory (s.indices p+denseOffset n col row+1)⟩

structure DenseFactors {n k:ℕ} (A:Matrix (Fin n) (Fin k) ℂ) (R:Matrix (Fin k) (Fin k) ℂ) (s:MachineState):Prop where
  size:k≤n
  separate:s.indices 178110+denseSize n≤s.indices 178111
  live:s.indices 178111+denseSize n≤s.indices 31
  columns:∀ i:Fin n,∀ j:Fin k,bankEntry s 178110 n j.val i.val=A i j
  triangular:∀ i j:Fin k,bankEntry s 178111 n j.val i.val=R i j
  lower:∀ (i j : Fin n), j < i → bankEntry s 178111 n j.val i.val=0

theorem bank_entry_of_prefix {s f:MachineState} (p n col row:ℕ) (pointer:f.indices p=s.indices p)
    (live:s.indices p+denseSize n≤s.indices 31) (cc:col<n) (rr:row<n)
    (mem:∀ a:ℕ,a<s.indices 31 → f.memory a=s.memory a):bankEntry f p n col row=bankEntry s p n col row:=by
  have add:=dense_cell_end cc rr
  unfold bankEntry
  rw [pointer,mem _ (by omega),mem _ (by omega)]

theorem dense_factors_transport {n k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {a f:MachineState} (h:DenseFactors A R a) (frame:QRTableFrame a f):DenseFactors A R f:=by
  have qp:=frame.indices 178110 (by decide) (by decide) (by decide) (by decide)
  have rp:=frame.indices 178111 (by decide) (by decide) (by decide) (by decide)
  have Qlive:a.indices 178110+denseSize n≤a.indices 31:=by have :=h.separate;have :=h.live;omega
  refine ⟨h.size,by rw [qp,rp];exact h.separate,by rw [rp];exact h.live.trans frame.frontier,?_,?_,?_⟩
  · intro i j
    exact (bank_entry_of_prefix _ _ _ _ qp Qlive (lt_of_lt_of_le j.isLt h.size) i.isLt frame.oldmem).trans (h.columns i j)
  · intro i j
    exact (bank_entry_of_prefix _ _ _ _ rp h.live (lt_of_lt_of_le j.isLt h.size) (lt_of_lt_of_le i.isLt h.size) frame.oldmem).trans (h.triangular i j)
  · intro i j lt
    exact (bank_entry_of_prefix _ _ _ _ rp h.live j.isLt i.isLt frame.oldmem).trans (h.lower i j lt)
end NLARootMixedQR
end
