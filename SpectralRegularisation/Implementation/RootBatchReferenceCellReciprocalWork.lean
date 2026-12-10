module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentGramWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.MomentGeometry
open scoped BigOperators

/-- The two factors use precisely the bounded source power and the
target coefficient that are retained in the stored feature expansion. -/
def reciprocalSum (z pole a:ℂ) (w:ℝ) (s:ℕ):ℂ:=
  ∑ j∈Finset.range s,((pole-a)/(w:ℂ))^j*((w:ℂ)/(z-a))^j/(z-a)

theorem reciprocal_sum_identity {z pole a:ℂ} {w:ℝ} (hw:0<w) (za:z≠a) (s:ℕ):
    (z-pole)*reciprocalSum z pole a w s=1-((pole-a)/(z-a))^s:=by
  let t:ℂ:=(pole-a)/(z-a)
  have wa:(w:ℂ)≠0:=by exact_mod_cast hw.ne'
  have az:z-a≠0:=sub_ne_zero.mpr za
  have coef:((pole-a)/(w:ℂ))*((w:ℂ)/(z-a))=t:=by dsimp [t];field_simp
  have diff:(z-pole)/(z-a)=1-t:=by dsimp [t];field_simp;ring
  induction s with
  | zero=>simp [reciprocalSum]
  | succ s ih=>
    have jump:reciprocalSum z pole a w (s+1)=reciprocalSum z pole a w s+t^s/(z-a):=by
      unfold reciprocalSum
      rw [Finset.sum_range_succ,←mul_pow,coef]
    rw [jump,mul_add,ih,pow_succ]
    change 1-t^s+(z-pole)*(t^s/(z-a))=1-t^s*t
    rw [show (z-pole)*(t^s/(z-a))=t^s*((z-pole)/(z-a)) by ring,diff]
    ring

theorem reciprocal_cell_error {z pole a u:ℂ} {w:ℝ} (hw:0<w) (inside:‖pole-a‖≤w)
    (accepted:8*w < ‖z-a‖) (s:ℕ):
    ‖u/(z-pole)-u*reciprocalSum z pole a w s‖≤(1/8:ℝ)^s*‖u/(z-pole)‖:=by
  have positive:0<‖z-a‖:=by linarith
  have za:z≠a:=sub_ne_zero.mp (norm_pos_iff.mp positive)
  have zl:z-pole≠0:=by intro e;have eq:=sub_eq_zero.mp e;rw [eq] at accepted;linarith
  have id:=reciprocal_sum_identity hw za s (pole:=pole)
  have expand:u/(z-pole)-u*reciprocalSum z pole a w s=
      ((pole-a)/(z-a))^s*(u/(z-pole)):=by
    apply (mul_right_cancel₀ zl)
    calc
      _=u-u*((z-pole)*reciprocalSum z pole a w s):=by field_simp
      _=u-u*(1-((pole-a)/(z-a))^s):=by rw [id]
      _=_:=by field_simp;ring
  have small:‖(pole-a)/(z-a)‖≤(1/8:ℝ):=by
    rw [norm_div];apply (div_le_iff₀ positive).2;linarith
  rw [expand,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) small s) (norm_nonneg _)
end NLARootBatch.MomentGeometry
end
