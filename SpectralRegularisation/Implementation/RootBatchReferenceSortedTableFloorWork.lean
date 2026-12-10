module

public import SpectralRegularisation.Implementation.RootBatchReferenceObservedBitsWork
public import SpectralRegularisation.Implementation.RootBatchSortedPrecisionFieldsWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.ReferenceTransport
open DeterministicSpectralRegularisation NLARootLocalStagePotential NLARootBatch.ReferencePrecision
  NLAIndividualReferenceSelector NLARootBatch.PrecisionGroups

/-- The actual precision records meet the dimension threshold for building
both packed QR tables, including at a precision-group transition. -/
theorem observed_table_dimension_budget (p:Parameters) (ready:MachineState) (i:Fin p.n) :
    let levels:=fun j:Fin p.n=>recordLevel p.L (weight ready j)
    let bits:=2^orderedLevel levels i
    (2*p.n)^20≤2^bits ∧ (2*p.n)^4≤2^bits := by
  intro levels bits
  let j:=sortedPermutation levels i
  have lim:= (level_floors p).2.1
  have margin:= (precision_bit_window p.L (weight ready j)).1
  change sharedBits p.L+weight ready j≤bits at margin
  unfold sharedBits at margin
  have e:Nat.clog 2 (2*p.n)*20≤bits:=by omega
  have lb : 2*p.n≤2^Nat.clog 2 (2*p.n):=Nat.le_pow_clog (by decide) _
  have hi : (2*p.n)^20 ≤ 2^bits := by
    calc
      _ ≤ (2^Nat.clog 2 (2*p.n))^20 := Nat.pow_le_pow_left lb _
      _ = 2^(Nat.clog 2 (2*p.n)*20) := (pow_mul _ _ _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) e
  have nonzero:0<2*p.n:=by have :=p.order;omega
  exact ⟨hi,(Nat.pow_le_pow_right nonzero (show 4≤20 by decide)).trans hi⟩

end NLARootBatch.ReferenceTransport
end
