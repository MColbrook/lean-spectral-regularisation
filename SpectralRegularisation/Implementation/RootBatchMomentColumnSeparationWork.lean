module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentConstruction
/-- Reuse the standard natural remainder identities to distinguish column
IDs, even when the row order in a physical neighborhood is not monotone. -/
theorem matrix_indices_distinct_of_columns (D r s c d : ℕ) (cD : c<D) (dD : d<D) (different : c≠d) :
    r*D+c≠s*D+d := by
  intro equal
  have same:=congrArg (fun t=>t%D) equal
  have columns:c=d:=by simpa [Nat.add_mod,Nat.mul_mod,Nat.mod_eq_of_lt cD,Nat.mod_eq_of_lt dD] using same
  exact different columns
theorem matrix_column_word_separation (B D r s c d : ℕ) (cD : c<D) (dD : d<D) (different : c≠d) :
    B+2*(r*D+c)+2≤B+2*(s*D+d) ∨ B+2*(s*D+d)+2≤B+2*(r*D+c) := by
  have neq:=matrix_indices_distinct_of_columns D r s c d cD dD different
  rcases lt_or_gt_of_ne neq with lower|upper
  · left;omega
  · right;omega
#print axioms matrix_indices_distinct_of_columns
#print axioms matrix_column_word_separation
end NLARootBatch.MomentConstruction
end
