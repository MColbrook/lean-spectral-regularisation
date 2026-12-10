module

public import SpectralRegularisation
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

/-! Exact kernel-checked rational margins for the exponent 19/10.
No numerical approximation, execution or recurrence premise is introduced. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRecursionContraction

theorem rpow_lt_from_tenth (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^19<y^10) : x^(19/10:ℝ)<y := by
  apply (pow_lt_pow_iff_left₀ (Real.rpow_nonneg hx _) hy (by decide : (10:ℕ)≠0)).mp
  have heq : (x^(19/10:ℝ))^10=x^19 := by
    calc
      _=(x^(19/10:ℝ))^((10:ℕ):ℝ) := (Real.rpow_natCast (x^(19/10:ℝ)) 10).symm
      _=x^((19/10:ℝ)*((10:ℕ):ℝ)) := (Real.rpow_mul hx (19/10:ℝ) ((10:ℕ):ℝ)).symm
      _=x^(19:ℝ) := by congr 1;norm_num
      _=x^19 := Real.rpow_natCast x 19
  rw [heq]
  exact h

theorem derivative_fraction : (31/200:ℝ)^(19/10:ℝ)<29/1000 := by
  apply rpow_lt_from_tenth (31/200) (29/1000) (by norm_num) (by norm_num)
  norm_num

theorem small_child_fraction : (1/50:ℝ)^(19/10:ℝ)<3/5000 := by
  apply rpow_lt_from_tenth (1/50) (3/5000) (by norm_num) (by norm_num)
  norm_num

theorem large_child_fraction : (49/50:ℝ)^(19/10:ℝ)<963/1000 := by
  apply rpow_lt_from_tenth (49/50) (963/1000) (by norm_num) (by norm_num)
  norm_num

theorem three_fraction_sum :
    (31/200:ℝ)^(19/10:ℝ)+(1/50:ℝ)^(19/10:ℝ)+(49/50:ℝ)^(19/10:ℝ)<4963/5000 ∧
    (4963/5000:ℝ)<993/1000 := by
  have h1:=derivative_fraction
  have h2:=small_child_fraction
  have h3:=large_child_fraction
  constructor <;> linarith

theorem symmetric_children (M x p : ℝ) (hM : 0 ≤ M) (hp : 1 ≤ p)
    (hLower : M/50 ≤ x) (hUpper : x ≤ 49*M/50) :
    x^p+(M-x)^p ≤ ((1/50:ℝ)^p+(49/50:ℝ)^p)*M^p := by
  by_cases hz : M=0
  · have hx : x=0 := by rw [hz] at hLower hUpper;linarith
    have hp0 : p≠0 := by linarith
    simp [hz,hx,Real.zero_rpow hp0]
  have hMpos : 0<M := lt_of_le_of_ne hM (Ne.symm hz)
  let a : ℝ := M/50
  let b : ℝ := 49*M/50
  have ha : 0 ≤ a := by dsimp [a];positivity
  have hb : 0 ≤ b := by dsimp [b];positivity
  have hab : 0<b-a := by dsimp [a,b];linarith
  have hax : a ≤ x := hLower
  have hxb : x ≤ b := hUpper
  let u : ℝ := (b-x)/(b-a)
  let v : ℝ := (x-a)/(b-a)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxb) (le_of_lt hab)
  have hv : 0 ≤ v := div_nonneg (sub_nonneg.mpr hax) (le_of_lt hab)
  have huv : u+v=1 := by dsimp [u,v];field_simp [ne_of_gt hab] <;> ring
  have hmix : u*a+v*b=x := by dsimp [u,v];field_simp [ne_of_gt hab] <;> ring
  have habM : a+b=M := by dsimp [a,b];ring
  have hmix' : u*b+v*a=M-x := by
    have h : u*b+v*a+x=(u+v)*(a+b) := by rw [←hmix];ring
    rw [huv,habM] at h
    linarith
  have h1:= (convexOn_rpow hp).2 ha hb hu hv huv
  have h2:= (convexOn_rpow hp).2 hb ha hu hv huv
  simp only [smul_eq_mul] at h1 h2
  rw [hmix] at h1
  rw [hmix'] at h2
  have hEnd : u*a^p+v*b^p+(u*b^p+v*a^p)=a^p+b^p := by
    calc
      _=(u+v)*(a^p+b^p) := by ring
      _=a^p+b^p := by rw [huv];ring
  have hsum : x^p+(M-x)^p ≤ a^p+b^p := by linarith
  have hA : a=(1/50:ℝ)*M := by dsimp [a];ring
  have hB : b=(49/50:ℝ)*M := by dsimp [b];ring
  calc
    _ ≤ a^p+b^p := hsum
    _=((1/50:ℝ)^p+(49/50:ℝ)^p)*M^p := by
      rw [hA,hB,Real.mul_rpow (by norm_num) hM,Real.mul_rpow (by norm_num) hM]
      ring

theorem symmetric_children_nineteen_tenths (M x : ℝ) (hM : 0 ≤ M)
    (hLower : M/50 ≤ x) (hUpper : x ≤ 49*M/50) :
    x^(19/10:ℝ)+(M-x)^(19/10:ℝ) ≤ (4818/5000:ℝ)*M^(19/10:ℝ) := by
  have h:=symmetric_children M x (19/10) hM (by norm_num) hLower hUpper
  have hS : (1/50:ℝ)^(19/10:ℝ)+(49/50:ℝ)^(19/10:ℝ) ≤ 4818/5000 := by
    linarith [small_child_fraction,large_child_fraction]
  exact h.trans (mul_le_mul_of_nonneg_right hS (Real.rpow_nonneg hM _))

end NLARootRecursionContraction
end
