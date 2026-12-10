module

public import SpectralRegularisation.Implementation.RootIndividualReferenceAlgebraWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPoleDistanceWork

@[expose] public section

/-! Quantitative estimates for the actual normalization denominators.
The later machine call can return any denominator in its certified
norm window. Both denominators are included in the complex core. -/
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open Matrix WithLp DeterministicSpectralRegularisation NLARootOldPoleOneColumn
  NLARootLocalStagePotential NLARootFirstIndividualUpdate NLAIndividualCoordinateAdjustment
open scoped BigOperators Matrix.Norms.L2Operator

theorem column_div_norm {n : ℕ} (x : Fin n→ℂ) (a : ℝ) (ha : 0<a) :
    a*‖normalizedColumn x a‖=‖euclidean x‖ := by
  have eq : normalizedColumn x a=((a:ℂ)⁻¹) • column x := by
    ext i j
    simp [normalizedColumn,column,div_eq_mul_inv,mul_comm]
  rw [eq,norm_smul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha,column_norm]
  change a*(a⁻¹*‖euclidean x‖)=_
  field_simp

theorem row_div_norm {n : ℕ} (x : Fin n→ℂ) (a : ℝ) (ha : 0<a) :
    a*‖normalizedRow x a‖=‖euclidean x‖ := by
  have eq : normalizedRow x a=normalizedColumn (fun i=>star (x i)) a := by
    ext i j
    simp [normalizedRow,normalizedColumn,column]
  rw [eq,column_div_norm _ _ ha]
  exact euclidean_star_norm x

theorem coordinate_core_bound {n : ℕ} (X W : CMatrix n) (u v : Fin n→ℂ) (a b : ℝ)
    (ha : 0<a) (hb : 0<b) (t : ℂ) (ht : ‖t‖≤1) (hu : ‖euclidean u‖≤1) (hv : ‖euclidean v‖≤1)
    (hq : 1/2≤‖normalizedColumn (W.mulVec u) a‖)
    (hs : 1/2≤‖normalizedRow (vecMul v X) b‖) :
    ‖scalarCore (t*(a:ℂ)*(b:ℂ))‖ ≤ 4*‖W‖*‖X‖ := by
  have A:=column_div_norm (W.mulVec u) a ha
  have B:=row_div_norm (vecMul v X) b hb
  have x1 : ‖euclidean (W.mulVec u)‖≤‖W‖*‖euclidean u‖:=Matrix.l2_opNorm_mulVec W (euclidean u)
  have x:=x1.trans (by simpa using mul_le_mul_of_nonneg_left hu (norm_nonneg W))
  have y:=(row_action_norm_le X v).trans (by simpa using mul_le_mul_of_nonneg_left hv (norm_nonneg X))
  have aa : a≤2*‖W‖:=by nlinarith only [A,x,mul_le_mul_of_nonneg_left hq ha.le]
  have bb : b≤2*‖X‖:=by nlinarith only [B,y,mul_le_mul_of_nonneg_left hs hb.le]
  rw [scalar_norm,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos ha,abs_of_pos hb]
  calc
    _≤(1*a)*b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht ha.le) hb.le
    _≤(2*‖W‖)*(2*‖X‖):=by rw [one_mul];exact mul_le_mul aa bb hb.le (by positivity)
    _=_:=by ring

theorem original_core_envelope (p : Parameters) :
    4*((2:ℝ)^basisExponent p.n p.L)*((2:ℝ)^basisExponent p.n p.L) ≤ H p := by
  rw [show (4:ℝ)=(2:ℝ)^2 by norm_num,←pow_add,←pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  apply le_trans _ (floor_margin _ _ p.order p.level_positive)
  unfold floorExponent
  omega

end NLARootIndividualReference
end
