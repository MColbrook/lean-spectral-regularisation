module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedQRFrameWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootBatch.Packed
/-- The packed banks use encoded precision at 178102, and do not read the
plain QR bit port 178103. They survive even if the source producer binds
that latter field for the first time. -/
theorem column_packed_table {n : ℕ} {left : Bool} {levels : Fin n→ℕ} {i:Fin n} {s f:MachineState} {t:ℕ}
    (run:execute (columnProgram left) t s=some f) (h:Column left levels s i f)
    {adj:Bool} {rows cols bits:ℕ} {mat:Bool→ℕ→ℕ→ℝ} (bank:QRTableSource s adj rows cols bits mat) :
    QRTableSource f adj rows cols bits mat := by
  obtain ⟨ip,rp⟩:=column_table_ports run
  have cp (p:Bool) : f.indices (qrMatrixPort adj (if p then 1 else 0))=s.indices (qrMatrixPort adj (if p then 1 else 0)):=by
    apply ip <;> cases adj <;> cases p <;> decide
  have bp (p:Bool) : f.indices (qrMatrixPort adj (if p then 3 else 2))=s.indices (qrMatrixPort adj (if p then 3 else 2)):=by
    apply ip <;> cases adj <;> cases p <;> decide
  refine ⟨(ip 178100 (by decide) (by decide) (by decide)).trans bank.dim,
    (ip 178101 (by decide) (by decide) (by decide)).trans bank.rank,bank.small,bank.positive,bank.budget,
    (ip 178102 (by decide) (by decide) (by decide)).trans bank.bits,
    (rp _ (by decide)).trans bank.mesh,(rp _ (by decide)).trans bank.shift,(rp _ (by decide)).trans bank.radix,
    (rp _ (by cases adj <;> decide)).trans bank.power,bank.entries,?_,?_,?_⟩
  · intro p;rw [cp];exact (bank.cols p).trans (column_grows h)
  · intro p;rw [bp];exact (bank.biases p).trans (column_grows h)
  · intro p;rw [cp,bp];exact (bank.stored p).transport _ (bank.cols p) (bank.biases p) h.prefix_memory
end NLARootBatch.ReferenceTransport
end
