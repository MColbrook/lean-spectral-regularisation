module

public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnPortsWork
public import SpectralRegularisation.Implementation.RootBatchReferenceSortedColumnNormWork
public import SpectralRegularisation.Implementation.RootAssemblyQRDenseBankStateWork
public import SpectralRegularisation.Implementation.RootBatchQRPhysicalTwoPassWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 15000
namespace NLARootBatch.ReferenceTransport
open Matrix DeterministicSpectralRegularisation NLARootIndividualReference NLARootLocalStagePotential
  NLARootBatch.PrecisionGroups NLARootBatch.Packed NLARootMixedQR
open scoped Matrix.Norms.L2Operator

theorem column_grows {n : ℕ} {left : Bool} {levels : Fin n→ℕ} {s f:MachineState} {i:Fin n}
    (h:Column left levels s i f) : s.indices 31≤f.indices 31 := by
  have span:=h.span
  have dst:=h.destination
  cases left <;> simp_all <;> omega

/-- A change of precision leaves the two physical dense banks intact. -/
theorem column_dense_factors {n k : ℕ} {A:Matrix (Fin n) (Fin k) ℂ} {R:Matrix (Fin k) (Fin k) ℂ}
    {left : Bool} {levels : Fin n→ℕ} {i:Fin n} {s f:MachineState} {t:ℕ}
    (run:execute (columnProgram left) t s=some f) (h:Column left levels s i f)
    (old:DenseFactors A R s) : DenseFactors A R f := by
  have ports:=(column_table_ports run).1
  have qp:=ports 178110 (by decide) (by decide) (by decide)
  have rp:=ports 178111 (by decide) (by decide) (by decide)
  have qLive:s.indices 178110+denseSize n≤s.indices 31:=by have :=old.separate;have :=old.live;omega
  refine ⟨old.size,by rw [qp,rp];exact old.separate,by rw [rp];exact old.live.trans (column_grows h),?_,?_,?_⟩
  · intro i j
    exact (bank_entry_of_prefix _ _ _ _ qp qLive (j.isLt.trans_le old.size) i.isLt h.prefix_memory).trans (old.columns i j)
  · intro i j
    exact (bank_entry_of_prefix _ _ _ _ rp old.live (j.isLt.trans_le old.size) (i.isLt.trans_le old.size) h.prefix_memory).trans (old.triangular i j)
  · intro i j lt
    exact (bank_entry_of_prefix _ _ _ _ rp old.live j.isLt i.isLt h.prefix_memory).trans (old.lower i j lt)

/-- Within the active precision bank the existing Q and Q-adjoint packed
tables, including all their promised memory, are carried to the QR call. -/
theorem column_packed_frame {n : ℕ} {left : Bool} {levels : Fin n→ℕ} {i:Fin n} {s f:MachineState} {t:ℕ}
    (run:execute (columnProgram left) t s=some f) (h:Column left levels s i f)
    (bits:s.indices 178103=2^orderedLevel levels i) : QRTableFrame s f := by
  obtain ⟨ip,rp⟩:=column_table_ports run
  refine ⟨column_grows h,h.prefix_memory,?_,rp⟩
  intro j large _ dest _
  by_cases q : j=178103
  · subst j;exact h.bits.trans bits.symm
  · exact ip j large q dest

theorem qr_input_equiv (n:ℕ) (s:MachineState) : qrWords s (s.indices 178120) n=qrInput n s := by rfl

end NLARootBatch.ReferenceTransport
end
