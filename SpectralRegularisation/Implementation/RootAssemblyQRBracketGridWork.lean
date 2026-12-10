module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR
/-- A residual with known upper bound four is bracketed using just its
stored square: r²/4 is a positive lower endpoint. At 12b+6 halvings the
required relative tolerance already holds at this lower endpoint. -/
theorem upper_norm_grid (b:ℕ) (r:ℝ) (away:(4/5:ℝ)*((2:ℝ)^b)⁻¹≤r) (cap:r≤4):
    0<r^2/4 ∧ r^2/4≤r ∧
    (4-r^2/4)/(2:ℝ)^(12*b+6)≤(((2:ℝ)^b)⁻¹)^10*(r^2/4):=by
  let s:=((2:ℝ)^b)⁻¹
  have ps:0<s:=by dsimp [s];positivity
  change (4/5:ℝ)*s≤r at away
  have rp:0<r:=by linarith only [away,ps]
  have lo:0<r^2/4:=by positivity
  have le:r^2/4≤r:=by nlinarith only [mul_nonneg rp.le (sub_nonneg.mpr cap)]
  refine ⟨lo,le,?_⟩
  have factor:(2:ℝ)^(12*b+6)=((2:ℝ)^b)^12*64:=by rw [pow_add,Nat.mul_comm 12 b,pow_mul];norm_num
  have width:4/((2:ℝ)^(12*b+6))=s^12/16:=by
    rw [factor]
    dsimp only [s]
    field_simp
    ring
  have sq:((4/5:ℝ)*s)^2≤r^2:=(sq_le_sq₀ (by positivity) rp.le).mpr away
  have base:s^2/16≤r^2/4:=by nlinarith only [sq,sq_nonneg r]
  calc
    _ ≤ 4/((2:ℝ)^(12*b+6)):=by apply div_le_div_of_nonneg_right _ (by positivity);linarith only [lo]
    _ = s^12/16:=width
    _ ≤ s^10*(r^2/4):=by
      have h:=mul_le_mul_of_nonneg_left base (pow_nonneg ps.le 10)
      nlinarith only [h]
end NLARootMixedQR
end
