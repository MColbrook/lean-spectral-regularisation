module

public import Mathlib.Tactic

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootMixedQR

/-- With s = 2⁻ᵇ, the manuscript's precision floor implies the two
dimension-independent slack inequalities used by normalization. -/
theorem precision_floor {n b:ℕ} (hn:1≤n) (budget:(2*n)^4≤2^b) :
    let s:=((2:ℝ)^b)⁻¹
    0<s ∧ s≤1/16 ∧ 16*(n:ℝ)^2*s≤1:=by
  intro s
  have np:(1:ℝ)≤n:=by exact_mod_cast hn
  have prec:((2:ℝ)*n)^4≤2^b:=by exact_mod_cast budget
  have n2:(n:ℝ)^2≤(n:ℝ)^4:=pow_le_pow_right₀ np (by decide)
  have lo:16*(n:ℝ)^2≤(2:ℝ)^b:=by rw [mul_pow] at prec;norm_num at prec;linarith
  have unit:(1:ℝ)≤(n:ℝ)^2:=one_le_pow₀ np
  have sixteen:(16:ℝ)≤2^b:=by linarith
  have pos:0<(2:ℝ)^b:=by positivity
  refine ⟨by dsimp [s];positivity,?_,?_⟩
  · have bound:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<16) sixteen
    simpa only [s,one_div] using bound
  · change 16*(n:ℝ)^2*((2:ℝ)^b)⁻¹≤1
    simpa only [←div_eq_mul_inv,div_le_one pos] using lo

/-- Explicit constants turn the twice-orthogonalized residual overlap
into the required 2⁻²ᵇ bound after normalization. -/
theorem normalized_overlap {s n e d:ℝ} (ps:0<s) (tiny:s≤1/16) (nn:0≤n)
    (floor:16*n^2*s≤1) (en:0≤e) (eb:e≤n*s^2) (dl:(4/5:ℝ)*s≤d) :
    (4*e^2+5*s^20)/d≤s^2:=by
  have ds:0<d:=by linarith only [ps,dl]
  have s1:s≤1:=by linarith only [tiny]
  have pow17:s^17≤s:=by simpa only [pow_one] using pow_le_pow_of_le_one ps.le s1 (by decide:1≤17)
  have sm:5*s^17≤1/2:=by linarith only [pow17,tiny]
  have e2:e^2≤(n*s^2)^2:=by gcongr
  have f:4*n^2*s≤1/4:=by linarith only [floor]
  have f3:=mul_le_mul_of_nonneg_right f (by positivity:0≤s^3)
  have sm3:=mul_le_mul_of_nonneg_right sm (by positivity:0≤s^3)
  have d2:=mul_le_mul_of_nonneg_right dl (sq_nonneg s)
  apply (div_le_iff₀ ds).mpr
  nlinarith only [e2,f3,sm3,d2,pow_nonneg ps.le 3]

/-- An upper squared-comparison estimate for a positive residual norm
is sufficient for the diagonal Gram defect after scaling that column. -/
theorem normalized_square {s r d:ℝ} (ps:0<s) (tiny:s≤1/16) (pr:0<r)
    (lower:r≤d) (upper:d≤(1+s^10)*r) : |(r/d)^2-1|≤s^2:=by
  have pd:0<d:=pr.trans_le lower
  have s1:s≤1:=by linarith only [tiny]
  have p8:s^8≤s:=by simpa only [pow_one] using pow_le_pow_of_le_one ps.le s1 (by decide:1≤8)
  have p2:=mul_le_mul_of_nonneg_right p8 (sq_nonneg s)
  have sm:=mul_le_mul_of_nonneg_right tiny (sq_nonneg s)
  have h10:2*s^10≤s^2:=by nlinarith only [p2,sm,sq_nonneg s]
  have t0:0≤r/d:=div_nonneg pr.le pd.le
  have t1:r/d≤1:=(div_le_one pd).mpr lower
  have tdiff:1-r/d≤s^10:=by
    have bound:=mul_le_mul_of_nonneg_left lower (pow_nonneg ps.le 10)
    have rearr: (1-s^10)*d≤r:=by nlinarith only [upper,bound]
    have h:1-s^10≤r/d:=(le_div_iff₀ pd).mpr rearr
    linarith only [h]
  have sq:(r/d)^2≤1:=by nlinarith only [mul_nonneg t0 (sub_nonneg.mpr t1),t1]
  rw [abs_of_nonpos (sub_nonpos.mpr sq)]
  nlinarith only [tdiff,h10,sq_nonneg (1-r/d)]

theorem reconstruction_precision {s:ℝ} (ps:0<s) (tiny:s≤1/16) : 2*s^20≤s^8:=by
  have p12:s^12≤s:=by simpa only [pow_one] using pow_le_pow_of_le_one ps.le (by linarith only [tiny]) (by decide:1≤12)
  have sm:2*s^12≤1:=by linarith only [p12,tiny]
  have h:=mul_le_mul_of_nonneg_right sm (pow_nonneg ps.le 8)
  nlinarith only [h]
end NLARootMixedQR
end
