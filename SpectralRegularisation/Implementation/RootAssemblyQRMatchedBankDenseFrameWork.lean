module

public import SpectralRegularisation.Implementation.RootAssemblyQRPackedTableBelowDenseWork
public import SpectralRegularisation.Implementation.RootBatchQRPlaneSlotsWork
public import SpectralRegularisation.Implementation.RootBatchQRMatchedBankWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
open Matrix DeterministicSpectralRegularisation NLARootBatch.Packed

theorem placement_below_dense {a:MachineState} {N j B limit:ℕ} (rank:j≤N) (loc:QRPlanePlacement a N B)
    (before:B+8*N≤limit) (adj:Bool):TableBelow a adj N j limit:=by
  constructor
  · intro im
    have h: a.indices (qrMatrixPort adj (if im then 1 else 0))+N≤limit:=by
      have v:=(loc.span adj im (!adj)).trans before
      cases adj <;> cases im <;> exact v
    cases adj <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega
  · intro im
    have h: a.indices (qrMatrixPort adj (if im then 3 else 2))+N≤limit:=by
      have v:=(loc.span adj im adj).trans before
      cases adj <;> cases im <;> exact v
    cases adj <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem matched_bank_after_dense {n k b B:ℕ} {a f:MachineState} {Q:Matrix (Fin n) (Fin k) ℂ}
    (bank:MatchedQRBank a b Q) (loc:QRPlanePlacement a n B) (before:B+8*n≤a.indices 178110)
    (front:a.indices 31≤f.indices 31)
    (idx:∀ (i : ℕ), 178100 ≤ i → i<178150 → i≠178120 → i≠178121 → f.indices i=a.indices i)
    (reg:∀ (i : ℕ), 178100 ≤ i → f.registers i=a.registers i)
    (mem:∀ i:ℕ,i<a.indices 178110 → f.memory i=a.memory i):
    MatchedQRBank f b Q ∧ QRPlanePlacement f n B:=by
  obtain ⟨mat,prior,pr,ad⟩:=bank
  refine ⟨⟨mat,fun side=>table_after_dense_commit (prior side) (placement_below_dense (prior side).small loc before side) front idx reg mem,pr,ad⟩,?_,loc.room.trans front⟩
  intro side im extra
  exact (idx _ (by cases side <;> cases im <;> cases extra <;> decide)
    (by cases side <;> cases im <;> cases extra <;> decide)
    (by cases side <;> cases im <;> cases extra <;> decide)
    (by cases side <;> cases im <;> cases extra <;> decide)).trans (loc.pointers side im extra)
end NLARootMixedQR
end
