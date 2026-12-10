module

public import SpectralRegularisation.Implementation.PolynomialCoefficientL1Work
public import SpectralRegularisation.Implementation.BalancedRecoveryErrorBudgetWork
public import SpectralRegularisation.Implementation.RootQuerySplitWork

@[expose] public section

/-! Source20m+20 child precision, actual root rescaling, and the finite
coefficient-error merge. These are pure polynomial consequences to be used
with actual child executions. No child trace or computed factor is asserted
to exist here. Attribution: checked L1 submultiplicativity, finite dyadic
headroom and the exact normalized root-product identity are reused. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFactorErrorMerge
open Polynomial NLAPolynomialCoefficientL1 NLARootQuerySplit
  NLARootCircleNormalizationMath NLARootPrecisionProgram NLABalancedRecoveryErrorBudget
open scoped BigOperators Classical

def rescaledPolynomial (k : ℕ) (p : ℂ[X]) : ℂ[X] :=
  NLAGeometricCoefficientScalePolynomial.scaledPolynomial ((2:ℝ)^k) (1/2) p

def childError (m b : ℕ) : ℝ := (2:ℝ)^m*(1/2:ℝ)^(precisionB m b)

theorem coefficientNorm_eq (p : ℂ[X]) : NLARootResidualCover.coefficientNorm p=coeffNorm p := by
  simp only [NLARootResidualCover.coefficientNorm,coeffNorm,Polynomial.sum_def]

theorem coeffNorm_sub_comm (p q : ℂ[X]) : coeffNorm (p-q)=coeffNorm (q-p) := by
  rw [show p-q=-(q-p) by ring,coeffNorm_neg]

theorem comp_half_norm_le (p : ℂ[X]) : coeffNorm (p.comp (C ((1/2:ℝ):ℂ)*X)) ≤ coeffNorm p := by
  apply coeffNorm_le_of_coeff_le
  intro i
  rw [Polynomial.comp_C_mul_X_coeff,norm_mul,norm_pow]
  have hPower : ‖((1/2:ℝ):ℂ)‖^i ≤ 1 := pow_le_one₀ (norm_nonneg _) (by norm_num)
  nlinarith [norm_nonneg (p.coeff i)]

theorem rescaled_norm_le (k : ℕ) (p : ℂ[X]) :
    coeffNorm (rescaledPolynomial k p) ≤ (2:ℝ)^k*coeffNorm p := by
  unfold rescaledPolynomial NLAGeometricCoefficientScalePolynomial.scaledPolynomial
  rw [coeffNorm_C_mul]
  have hNorm : ‖(((2:ℝ)^k:ℝ):ℂ)‖=(2:ℝ)^k := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  rw [hNorm]
  exact mul_le_mul_of_nonneg_left (comp_half_norm_le p) (by positivity)

theorem rescaled_sub (k : ℕ) (p q : ℂ[X]) :
    rescaledPolynomial k (p-q)=rescaledPolynomial k p-rescaledPolynomial k q := by
  simp [rescaledPolynomial,NLAGeometricCoefficientScalePolynomial.scaledPolynomial,sub_mul,mul_sub]

theorem rescaled_eq_circle_half (k : ℕ) (p : ℂ[X]) :
    rescaledPolynomial k p=normalizedCircle k 0 (1/2) p := by
  simp [rescaledPolynomial,normalizedCircle]

theorem rescaled_normalization_two (k : ℕ) (p : ℂ[X]) :
    rescaledPolynomial k (normalizedCircle k 0 2 p)=p := by
  rw [rescaled_eq_circle_half]
  apply Polynomial.funext
  intro z
  rw [normalizedCircle_eval,normalizedCircle_eval]
  have hPoint : (0:ℂ)+((2:ℝ):ℂ)*(0+((1/2:ℝ):ℂ)*z)=z := by norm_num <;> ring
  rw [hPoint]
  have hScale : (((((1/2:ℝ)⁻¹)^k:ℝ):ℂ))*((((2:ℝ)⁻¹)^k:ℝ):ℂ)=1 := by
    have h : ((1/2:ℝ)⁻¹)^k*((2:ℝ)⁻¹)^k=1 := by
      rw [←mul_pow]
      norm_num
    exact_mod_cast h
  rw [←mul_assoc,hScale,one_mul]

theorem rescaled_rootProduct {k : ℕ} (values : Fin k → ℂ) :
    rescaledPolynomial k (∏ i,(X-C (values i)))=∏ i,(X-C (2*values i)) := by
  rw [rescaled_eq_circle_half,normalizedCircle_rootProduct values 0 (1/2) (by norm_num)]
  apply Finset.prod_congr rfl
  intro i hi
  congr 1
  congr 1
  norm_num [normalizedRoots,div_eq_mul_inv,mul_comm]

theorem rescaled_child_error {k : ℕ} (p : ℂ[X]) (values : Fin k → ℂ) (request : ℕ)
    (hError : coeffNorm ((∏ i,(X-C (values i)))-normalizedCircle k 0 2 p) ≤ (1/2:ℝ)^request) :
    coeffNorm (p-(∏ i,(X-C (2*values i)))) ≤ (2:ℝ)^k*(1/2:ℝ)^request := by
  let q : ℂ[X]:=∏ i,(X-C (values i))
  have hLinear : rescaledPolynomial k (normalizedCircle k 0 2 p-q)=p-∏ i,(X-C (2*values i)) := by
    rw [rescaled_sub,rescaled_normalization_two,rescaled_rootProduct]
  have hOpp : coeffNorm (normalizedCircle k 0 2 p-q) ≤ (1/2:ℝ)^request := by
    rw [coeffNorm_sub_comm]
    exact hError
  calc
    _ = coeffNorm (rescaledPolynomial k (normalizedCircle k 0 2 p-q)) := congrArg coeffNorm hLinear.symm
    _ ≤ (2:ℝ)^k*coeffNorm (normalizedCircle k 0 2 p-q) := rescaled_norm_le k _
    _ ≤ (2:ℝ)^k*(1/2:ℝ)^request := mul_le_mul_of_nonneg_left hOpp (by positivity)

theorem rootProduct_norm_three {k : ℕ} (values : Fin k → ℂ) (h : ∀ i,‖values i‖ ≤ 2) :
    coeffNorm (∏ i,(X-C (values i))) ≤ (3:ℝ)^k := by
  calc
    _ ≤ ∏ i,coeffNorm (X-C (values i)) := coeffNorm_prod_le Finset.univ _
    _ ≤ ∏ _i : Fin k,(3:ℝ) := by
      apply Finset.prod_le_prod₀
      · intro i hi;exact coeffNorm_nonneg _
      · intro i hi
        have ht:=coeffNorm_sub_le (X:ℂ[X]) (C (values i))
        rw [coeffNorm_X,coeffNorm_C] at ht
        linarith [h i]
    _ = (3:ℝ)^k := by simp

theorem product_error_bound (p F G U V : ℂ[X]) (M e d : ℝ) (hM : 0 ≤ M) (he : 0 ≤ e)
    (hF : coeffNorm F ≤ M) (hG : coeffNorm G ≤ M)
    (hEF : coeffNorm (F-U) ≤ e) (hEG : coeffNorm (G-V) ≤ e)
    (hResidual : coeffNorm (p-F*G) ≤ d) :
    coeffNorm (p-U*V) ≤ d+2*M*e+e^2 := by
  have hU : coeffNorm U ≤ M+e := by
    have h:=(coeffNorm_sub_le F (F-U)).trans (add_le_add hF hEF)
    simpa only [sub_sub_cancel] using h
  have hA : coeffNorm ((F-U)*G) ≤ e*M :=
    (coeffNorm_mul_le _ _).trans (mul_le_mul hEF hG (coeffNorm_nonneg _) he)
  have hB : coeffNorm (U*(G-V)) ≤ (M+e)*e :=
    (coeffNorm_mul_le _ _).trans (mul_le_mul hU hEG (coeffNorm_nonneg _) (by positivity))
  have hIdentity : p-U*V=((p-F*G)+(F-U)*G)+U*(G-V) := by ring
  rw [hIdentity]
  have h0:=coeffNorm_add_le ((p-F*G)+(F-U)*G) (U*(G-V))
  have h1:=coeffNorm_add_le (p-F*G) ((F-U)*G)
  nlinarith

theorem childError_nonneg (m b : ℕ) : 0 ≤ childError m b := by unfold childError;positivity

theorem childError_small (m b : ℕ) : childError m b ≤ (1/2:ℝ)^(b+4) := by
  exact half_headroom m (precisionB m b) (b+4) (by unfold precisionB;omega)

theorem weighted_childError_small (m b : ℕ) : (3:ℝ)^m*childError m b ≤ (1/2:ℝ)^(b+4) := by
  have hPower : (4:ℝ)^m*(2:ℝ)^m=(2:ℝ)^(3*m) := by
    rw [←mul_pow,show (4:ℝ)*2=2^3 by norm_num,←pow_mul]
  calc
    _ ≤ (4:ℝ)^m*childError m b := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) (by norm_num : (3:ℝ) ≤ 4) m) (childError_nonneg m b)
    _ = (2:ℝ)^(3*m)*(1/2:ℝ)^(precisionB m b) := by unfold childError;rw [←mul_assoc,hPower]
    _ ≤ _ := half_headroom (3*m) (precisionB m b) (b+4) (by unfold precisionB;omega)

theorem recursive_factor_error (m b : ℕ) (p F G U V : ℂ[X])
    (hF : coeffNorm F ≤ (3:ℝ)^m) (hG : coeffNorm G ≤ (3:ℝ)^m)
    (hEF : coeffNorm (F-U) ≤ childError m b) (hEG : coeffNorm (G-V) ≤ childError m b)
    (hResidual : coeffNorm (p-F*G) ≤ (1/2:ℝ)^(b+3)) :
    coeffNorm (p-U*V) < (1/2:ℝ)^b := by
  have he:=childError_nonneg m b
  have hBudget:=product_error_bound p F G U V ((3:ℝ)^m) (childError m b) ((1/2:ℝ)^(b+3))
    (by positivity) he hF hG hEF hEG hResidual
  have heSmall:=childError_small m b
  have hWeight:=weighted_childError_small m b
  have hHalf : (1/2:ℝ)^(b+4) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have heOne : childError m b ≤ 1 := heSmall.trans hHalf
  have heSquare : (childError m b)^2 ≤ (1/2:ℝ)^(b+4) := by nlinarith
  have hDyadic : (1/2:ℝ)^(b+3)+3*(1/2:ℝ)^(b+4) < (1/2:ℝ)^b := by
    rw [pow_add,pow_add]
    norm_num
    nlinarith [pow_pos (by norm_num : (0:ℝ) < 1/2) b]
  nlinarith

end NLARootFactorErrorMerge
end
