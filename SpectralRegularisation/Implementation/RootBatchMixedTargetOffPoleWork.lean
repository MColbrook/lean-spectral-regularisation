module

public import SpectralRegularisation.Implementation.RootBatchMixedTargetMeshErrorWork

@[expose] public section

/-! Componentwise accuracy at a selected target outside the single
near-pole location. Four real packed products give the complex numerator.
The mesh is a fixed multiple of the group precision in bits. -/
noncomputable section
set_option autoImplicit false
namespace NLARootBatch.Packed

theorem complex_product_error {z : ℂ} {a b c d A B C D η : ℝ}
    (zr : z.re=a-b) (zi : z.im=c+d)
    (ea : |a-A|≤η) (eb : |b-B|≤η) (ec : |c-C|≤η) (ed : |d-D|≤η) :
    ‖z-((A-B:ℝ):ℂ)-((C+D:ℝ):ℂ)*Complex.I‖≤4*η := by
  let w:=z-((A-B:ℝ):ℂ)-((C+D:ℝ):ℂ)*Complex.I
  have wr : w.re=(a-A)-(b-B):=by simp [w,zr];ring
  have wi : w.im=(c-C)+(d-D):=by simp [w,zi];ring
  have h:=Complex.norm_le_abs_re_add_abs_im w
  rw [wr,wi] at h
  linarith only [h,abs_sub (a-A) (b-B),abs_add_le (c-C) (d-D),ea,eb,ec,ed]

theorem far_division_error (z approx pole : ℂ) (t η : ℝ) (tiny : ‖z-approx‖≤η)
    (sep : ‖pole‖⁻¹≤4*t) :
    ‖z/pole-approx/pole‖≤4*t*η := by
  rw [←sub_div,norm_div,div_eq_mul_inv]
  calc
    _ ≤ η*(4*t):=mul_le_mul tiny sep (inv_nonneg.mpr (norm_nonneg _)) ((norm_nonneg _).trans tiny)
    _ = _:=by ring

theorem off_pole_precision (N T : ℝ) (n1 : 1≤N) (budget : (2*N)^4≤T) :
    4*T*(4*(N*((T⁻¹)^8*(16*N*T)+2*(T⁻¹)^8)))≤(N^12)⁻¹ := by
  have np : 0<N:=by linarith
  have t1 : 1≤T:=le_trans (one_le_pow₀ (by linarith : 1≤2*N)) budget
  have tp : 0<T:=by linarith
  have six : ((2*N)^4)^6≤T^6:=pow_le_pow_left₀ (by positivity) budget 6
  have powN : N^14≤N^24:=pow_le_pow_right₀ n1 (by decide)
  have quota : 288*N^14≤T^6:=by
    calc
      _ ≤ 16777216*N^24:=by gcongr <;> norm_num
      _ = ((2*N)^4)^6:=by ring
      _ ≤ _:=six
  have low : 2≤2*N*T:=by nlinarith only [mul_le_mul n1 t1 (by norm_num : (0:ℝ)≤1) (by linarith : 0≤N)]
  have scale : 4*T*(4*(N*(T⁻¹^8*(16*N*T)+2*T⁻¹^8)))≤288*N^2/T^6:=by
    field_simp [tp.ne']
    nlinarith only [low]
  apply scale.trans
  rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  simpa only [one_mul,show 288*N^2*N^12=288*N^14 by ring] using quota

end NLARootBatch.Packed
end
