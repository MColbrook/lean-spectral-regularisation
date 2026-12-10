module

public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork
public import SpectralRegularisation.Implementation.RootBatchQRPhysicalProductWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed

/-- The physical dense-Q column can be passed directly to a packed-row loader. -/
theorem dense_q_column {n k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {s:MachineState} (h:DenseFactors A R s) (j:Fin k):
    qrWords s (denseStart (s.indices 178110) n j.val) n=WithLp.toLp 2 (fun i=>A i j) ∧
    denseStart (s.indices 178110) n j.val+2*n≤s.indices 178111:=by
  refine ⟨?_,(dense_column_end (lt_of_lt_of_le j.isLt h.size) _).trans h.separate⟩
  ext i
  have eq:=h.columns i j
  unfold bankEntry at eq
  rw [dense_word_address] at eq
  exact eq

theorem dense_r_column {n k:ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {s:MachineState} (h:DenseFactors A R s) (j:Fin k):
    qrWords s (denseStart (s.indices 178111) n j.val) k=WithLp.toLp 2 (fun i=>R i j) ∧
    denseStart (s.indices 178111) n j.val+2*k≤s.indices 31:=by
  refine ⟨?_,?_⟩
  · ext i
    have eq:=h.triangular i j
    unfold bankEntry at eq
    rw [dense_word_address] at eq
    exact eq
  · have cap:=(dense_column_end (lt_of_lt_of_le j.isLt h.size) (s.indices 178111)).trans h.live
    have sz:=h.size
    omega
end NLARootMixedQR
end
