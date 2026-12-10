module

public import SpectralRegularisation.Implementation.RootBatchMomentSupportReindexWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
open scoped BigOperators
/-- Explicit bridge from the counted field-machine sum to its finite domain. -/
theorem fin_sum_nat (n : ℕ) (f : ℕ→ℂ) :
    (∑ i : Fin n,f i.val)=∑ i∈Finset.range n,f i := by
  apply Fin.sum_univ_eq_sum_range
#print axioms fin_sum_nat
end NLARootBatch.MomentConstruction
end
