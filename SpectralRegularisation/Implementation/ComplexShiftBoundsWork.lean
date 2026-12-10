module

public import SpectralRegularisation.Implementation.RootSeedOrderedShiftWork

@[expose] public section

/-! Flexible exact norm margin for the existing ordered real-shift lemma.
The six imported shift/gap proofs retain their attribution and zero repeated credit. -/
noncomputable section
set_option autoImplicit false
namespace NLAComplexShiftBounds
open NLARootSeedOrderedShift

theorem norm_shifted_le {n : ℕ} (nodes : Fin n → ℂ) (step R : ℝ)
    (hs : 0 ≤ step) (hR : ∀ i,‖nodes i‖≤R) (i : Fin n) :
    ‖shiftedNodes nodes step i‖≤R+(n:ℝ)*step := by
  have hd:=norm_shifted_sub_le nodes step hs i
  calc
    ‖shiftedNodes nodes step i‖=
        ‖(shiftedNodes nodes step i-nodes i)+nodes i‖ := by rw [sub_add_cancel]
    _ ≤ ‖shiftedNodes nodes step i-nodes i‖+‖nodes i‖ := norm_add_le _ _
    _ ≤ (n:ℝ)*step+R := add_le_add hd (hR i)
    _ = R+(n:ℝ)*step := add_comm _ _

theorem norm_shifted_le_three {n : ℕ} (nodes : Fin n → ℂ) (step : ℝ)
    (hs : 0 ≤ step) (hR : ∀ i,‖nodes i‖≤5/2)
    (hsmall : (n:ℝ)*step≤1/2) (i : Fin n) :
    ‖shiftedNodes nodes step i‖≤3 := by
  have hb:=norm_shifted_le nodes step (5/2) hs hR i
  linarith

end NLAComplexShiftBounds
end
