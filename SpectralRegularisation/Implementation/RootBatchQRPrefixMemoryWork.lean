module

public import SpectralRegularisation.Implementation.RootBatchQRTableAppendWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace NLARootBatch.Packed
open DeterministicSpectralRegularisation
def addBlockPrefix (mem : ℕ→ℝ) (base j : ℕ) (change : ℕ→ℝ) (x : ℕ):=
  if base≤x ∧ x<base+j then mem x+change (x-base) else mem x
theorem add_block_zero (mem : ℕ→ℝ) (base : ℕ) (change : ℕ→ℝ) :
    addBlockPrefix mem base 0 change=mem:=by funext x;simp [addBlockPrefix]
theorem add_block_before (mem : ℕ→ℝ) (base j : ℕ) (change : ℕ→ℝ) (x : ℕ) (outside : x<base ∨ base+j≤x) :
    addBlockPrefix mem base j change x=mem x:=by unfold addBlockPrefix;split <;> first | rfl | omega
theorem add_block_step (mem : ℕ→ℝ) (base j : ℕ) (change : ℕ→ℝ) :
    Function.update (addBlockPrefix mem base j change) (base+j) (mem (base+j)+change j)=addBlockPrefix mem base (j+1) change:=by
  funext x;by_cases eq : x=base+j
  · subst x;simp [addBlockPrefix]
  · rw [Function.update_of_ne eq]
    unfold addBlockPrefix
    by_cases before : base≤x ∧ x<base+j
    · have yes : base≤x ∧ x<base+(j+1):=by omega
      simp [before,yes]
    · have no : ¬ (base≤x ∧ x<base+(j+1)):=by omega
      simp [before,no]
end NLARootBatch.Packed
end
