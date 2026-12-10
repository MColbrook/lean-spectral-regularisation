module

public import SpectralRegularisation.Implementation.RootAssemblyActualPhaseCutoffWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootLocalStagePotential

/-- Exact integer floor cutoffs imply the stated real operation-count and conditioning exponents. -/
theorem real_child_power {d n a b:ℕ} (hb:0<b) (h:d^b≤n^a):
    (d:ℝ)≤(n:ℝ)^((a:ℝ)/(b:ℝ)):=by
  have hb':(b:ℝ)≠0:=by exact_mod_cast hb.ne'
  have id:((n:ℝ)^((a:ℝ)/(b:ℝ)))^b=(n:ℝ)^a:=by
    rw [←Real.rpow_mul_natCast (Nat.cast_nonneg n),div_mul_cancel₀ _ hb',Real.rpow_natCast]
  have natp:(d:ℝ)^b≤(n:ℝ)^a:=by exact_mod_cast h
  by_contra! bad
  have strict:=pow_lt_pow_left₀ bad (Real.rpow_nonneg (Nat.cast_nonneg n) _) hb.ne'
  rw [id] at strict
  exact (not_lt_of_ge natp) strict

/-- Every legal recursive input has the claimed dyadic level shift. -/
theorem next_level_le (p:Parameters) {d L:ℕ} (size:d≤p.n)
    (minimal:∀ l:ℕ,l<L → (2:ℝ)^l<64*(d:ℝ)/(p.delta/64)):
    L≤p.L+6:=by
  by_contra! h
  have strict:=minimal (p.L+6) h
  have hd:=p.delta_positive
  have sub:(d:ℝ)≤p.n:=by exact_mod_cast size
  have hi:64*(d:ℝ)/(p.delta/64)≤(2:ℝ)^(p.L+6):=calc
    _ = (64*(d:ℝ)/p.delta)*64:=by ring
    _ ≤ (64*(p.n:ℝ)/p.delta)*64:=by gcongr
    _ ≤ (2:ℝ)^p.L*64:=by gcongr;exact p.level_cover
    _ = _:=by rw [pow_add];norm_num
  exact (not_lt_of_ge hi) strict
end NLARootIndividualReference
end
