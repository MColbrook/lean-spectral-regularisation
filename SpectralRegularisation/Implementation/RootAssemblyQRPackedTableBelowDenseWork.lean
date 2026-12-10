module

public import SpectralRegularisation.Implementation.RootBatchQRTableFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open DeterministicSpectralRegularisation NLARootBatch.Packed

/-- All packed columns and row biases for this orientation lie before the
persistent dense banks. The packed bank can therefore be read after a dense commit. -/
structure TableBelow (a:MachineState) (adj:Bool) (N j limit:ℕ):Prop where
  cols:∀ p:Bool,a.indices (qrMatrixPort adj (if p then 1 else 0))+(if adj then N else j)≤limit
  biases:∀ p:Bool,a.indices (qrMatrixPort adj (if p then 3 else 2))+(if adj then j else N)≤limit

theorem table_after_dense_commit {a f:MachineState} {adj:Bool} {N j b limit:ℕ} {mat:Bool→ℕ→ℕ→ℝ}
    (h:QRTableSource a adj N j b mat) (loc:TableBelow a adj N j limit) (front:a.indices 31≤f.indices 31)
    (idx:∀ (i : ℕ), 178100 ≤ i → i<178150 → i≠178120 → i≠178121 → f.indices i=a.indices i)
    (reg:∀ (i : ℕ), 178100 ≤ i → f.registers i=a.registers i) (mem:∀ i:ℕ,i<limit → f.memory i=a.memory i):
    QRTableSource f adj N j b mat:=by
  have col (p : Bool) : f.indices (qrMatrixPort adj (if p then 1 else 0))=a.indices (qrMatrixPort adj (if p then 1 else 0)):=by
    apply idx <;> cases adj <;> cases p <;> decide
  have bias (p : Bool) : f.indices (qrMatrixPort adj (if p then 3 else 2))=a.indices (qrMatrixPort adj (if p then 3 else 2)):=by
    apply idx <;> cases adj <;> cases p <;> decide
  refine ⟨(idx _ (by decide) (by decide) (by decide) (by decide)).trans h.dim,
    (idx _ (by decide) (by decide) (by decide) (by decide)).trans h.rank,h.small,h.positive,h.budget,
    (idx _ (by decide) (by decide) (by decide) (by decide)).trans h.bits,
    (reg _ (by decide)).trans h.mesh,(reg _ (by decide)).trans h.shift,(reg _ (by decide)).trans h.radix,
    (reg _ (by cases adj <;> decide)).trans h.power,h.entries,?_,?_,?_⟩
  · intro p;rw [col];exact (h.cols p).trans front
  · intro p;rw [bias];exact (h.biases p).trans front
  · intro p;rw [col,bias];exact (h.stored p).transport _ (loc.cols p) (loc.biases p) mem
end NLARootMixedQR
end
