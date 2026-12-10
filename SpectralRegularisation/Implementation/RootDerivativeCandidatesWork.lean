module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterCallerWork
public import SpectralRegularisation.Implementation.RootPrecisionDomainWork
public import SpectralRegularisation.Implementation.HighDerivativeNormalizationWork

@[expose] public section

/-! Connect the genuine coefficient-residual output of a recursive derivative
call to the outer controller's ordinary candidate promise. The full indexed
root product retains all multiplicities. The recursive call is not asserted
to have executed here; its coefficient-error contract remains explicit.

Attribution: coefficient_error_matching and homotopy_root_norm_lt_two are
reused unchanged from the earlier checked coefficient-matching formalization;
the exact precision request and normalization are reused from RootPrecisionDomain
and HighDerivativeDomain. The matching namespaces are imported through the
accepted Solution: all seven original namespace blocks are byte-identical
there, so their standalone modules must not be reimported. Mathlib's finite
products and real powers are used. -/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativeCandidates
open Polynomial NLARootSplitNumerics NLAHighDerivativeDomain NLARootPrecisionProgram
  NLARootPrecisionDomain NLARootResidualCover NLARootConfiguration
open scoped BigOperators Classical

theorem rootProduct_monic (d : ℕ) (values : Fin d → ℂ) :
    (∏ i, (X-C (values i))).Monic :=
  monic_prod_of_monic _ _ (fun i _ => monic_X_sub_C (values i))

theorem rootProduct_natDegree (d : ℕ) (values : Fin d → ℂ) :
    (∏ i, (X-C (values i))).natDegree=d := by
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (values i))]
  simp

theorem requested_error_small (m d scale b : ℕ) (hd : 0 < d) :
    (1/2:ℝ)^childExponent m d scale b < ((2:ℝ)^d)⁻¹ := by
  have hExp : d < childExponent m d scale b := by
    unfold childExponent precisionB
    nlinarith
  calc
    _ = ((2:ℝ)^childExponent m d scale b)⁻¹ := by rw [one_div,inv_pow]
    _ < _ := (inv_lt_inv₀ (by positivity) (by positivity)).mpr
      (pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) hExp)

theorem matching_error_le_accuracy (m d scale b : ℕ) (hd : 0 < d) (hs : 0 < scale) :
    4*(d:ℝ)*((1/2:ℝ)^childExponent m d scale b)^((d:ℝ)⁻¹) ≤
      derivativeAccuracy m scale b := by
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have ha := derivativeAccuracy_positive m scale b hs
  have he : 0 ≤ (1/2:ℝ)^childExponent m d scale b := by positivity
  have hRoot : ((1/2:ℝ)^childExponent m d scale b)^((d:ℝ)⁻¹) ≤
      derivativeAccuracy m scale b/(8*(d:ℝ)) := by
    apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    rw [Real.rpow_inv_natCast_pow he hd.ne']
    exact requested_coefficient_error m d scale b hd hs
  calc
    _ ≤ 4*(d:ℝ)*(derivativeAccuracy m scale b/(8*(d:ℝ))) :=
      mul_le_mul_of_nonneg_left hRoot (by positivity)
    _ = derivativeAccuracy m scale b/2 := by field_simp [ne_of_gt hdR];ring
    _ ≤ derivativeAccuracy m scale b := by linarith

theorem normalization_root_iff (p : ℂ[X]) (m ell : ℕ) (hEll : ell ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (z : ℂ) :
    (normalizedDerivative p ell).IsRoot z ↔ ((derivative)^[ell] p).IsRoot z := by
  have hLeading : ((derivative)^[ell] p).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr
      (NLAHighDerivativeAlgebra.derivative_ne_zero p m ell hEll hMonic hDegree)
  simp only [IsRoot,normalizedDerivative,NLAComplexPolynomialScale.scaledPolynomial,
    eval_mul,eval_C,mul_eq_zero,inv_eq_zero,or_iff_right hLeading]

theorem candidates_of_coefficient_error (m b : ℕ) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (values : Fin (derivativeDegree m) → ℂ)
    (hResidual : coefficientNorm ((∏ i,(X-C (values i)))-
      normalizedDerivative p (derivativeOrder m)) ≤
      (1/2:ℝ)^childExponent m (derivativeDegree m) (dilation m) b) :
    (∀ i,‖values i‖ ≤ 2) ∧
      (∀ z : ℂ,((derivative)^[derivativeOrder m] p).IsRoot z →
        ∃ i,‖values i-z‖ ≤ derivativeAccuracy m (dilation m) b) := by
  let d := derivativeDegree m
  let q := normalizedDerivative p (derivativeOrder m)
  let v := ∏ i,(X-C (values i))
  let e := (1/2:ℝ)^childExponent m d (dilation m) b
  have hd : 0 < d := (derivative_degree_bounds m hm).1
  have hEll : derivativeOrder m ≤ m := (derivative_order_bounds m hm).2.le
  have hqMonic : q.Monic := normalizedDerivative_monic p m _ hEll hMonic hDegree
  have hqDegree : q.natDegree=d :=
    NLAHighDerivativeNormalization.normalizedDerivative_natDegree p m _ hEll hMonic hDegree
  have hqUnit : ∀ z : ℂ,q.IsRoot z → ‖z‖ ≤ 1 :=
    normalizedDerivative_disk p m _ hEll hMonic hDegree hUnit
  obtain ⟨roots,hFactor⟩:=exists_monic_root_factorization q hqMonic hqDegree
  have hRoots (i : Fin d) : ‖roots i‖ ≤ 1 := by
    apply hqUnit
    change q.eval (roots i)=0
    rw [hFactor,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have hvMonic : v.Monic := rootProduct_monic d values
  have hvDegree : v.natDegree=d := rootProduct_natDegree d values
  have hSmall : e < ((2:ℝ)^d)⁻¹ := requested_error_small m d (dilation m) b hd
  have hRes : coefficientNorm (v-q) ≤ e := hResidual
  obtain ⟨σ,hMatch⟩:=NLACoefficientRootMatching.coefficient_error_matching hd q v
    hqMonic hvMonic hqDegree hvDegree roots values hFactor rfl hRoots e hRes hSmall
  constructor
  · intro i
    have hVDeg : (v-q).natDegree ≤ d :=
      (natDegree_sub_le v q).trans (by simp only [hvDegree,hqDegree,max_self];exact le_rfl)
    have hRoot : v.eval (values i)=0 := by
      dsimp [v]
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have hOne : (homotopyPolynomial q v 1).eval (values i)=0 := by
      simpa [homotopyPolynomial] using hRoot
    exact (homotopy_root_norm_lt_two q v roots hFactor hRoots hVDeg e hRes hSmall
      1 (by norm_num) (by norm_num) (values i) hOne).le
  · intro z hz
    have hzq : q.IsRoot z :=
      (normalization_root_iff p m _ hEll hMonic hDegree z).mpr hz
    have hZero : ∏ j,(z-roots j)=0 := by
      simpa only [IsRoot,hFactor,eval_prod,eval_sub,eval_X,eval_C] using hzq
    obtain ⟨i,_,hi⟩:=Finset.prod_eq_zero_iff.mp hZero
    have hzi : z=roots i := sub_eq_zero.mp hi
    refine ⟨σ i,?_⟩
    rw [hzi,norm_sub_rev]
    exact (hMatch i).trans
      (matching_error_le_accuracy m d (dilation m) b hd (by unfold dilation;omega))

end NLARootDerivativeCandidates
end
