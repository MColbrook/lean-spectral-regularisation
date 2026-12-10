module

public import SpectralRegularisation.Implementation.RootBatchQRAppendProgressWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 550000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation NLANodewiseQuotient
theorem allocate_empty_qr_tables (a : MachineState) (pc : a.pc=0) (N b : ℕ) (dim : a.indices 178100=N)
    (mat : Bool→Bool→ℕ→ℕ→ℝ) :
    ∃ t f,execute qrAllocatePlanes t a=some f ∧ Halted qrAllocatePlanes f ∧ t≤32*N+19 ∧
      QRPlanePlacement f N (a.indices 31) ∧ (∀ key,qrPlaneData f key N 0 b mat f.memory) ∧
      f.indices 31=a.indices 31+8*N ∧ (∀ x,x<a.indices 31 → f.memory x=a.memory x):=by
  obtain ⟨t,f,go,hh,cost,front,ptr,values,keep,_,_⟩:=qr_allocate_planes a pc N dim
  refine ⟨t,f,go,hh,cost,⟨?_,front.ge⟩,?_,front,keep⟩
  · intro adj imag ex;rw [qr_slice_port];exact ptr adj imag (if ex then adj else !adj)
  · rintro ⟨adj,imag⟩;cases adj
    · refine ⟨by simp,?_⟩;intro i hi
      exact (values false imag true i hi).trans (by simp [preparePackedMatrix])
    · refine ⟨?_,by simp⟩;intro i hi
      exact (values true imag false i hi).trans (by simp [preparePackedMatrix])
end NLARootBatch.Packed
end
