module

/- Derivative recursive-call domain. Reuses Mathlib's Gauss-Lucas theorem
   (Yury Kudryashov, 2025, Apache2), convex-hull containment and the previously
   checked actual normalization algebra. This is a domain proof, not a claim
   that a recursive root approximation call has executed. -/
public import SpectralRegularisation.Implementation.HighDerivativeAlgebraWork
public import SpectralRegularisation.Implementation.PolynomialNormalizationWork203502Dependency
public import Mathlib.Analysis.Complex.Polynomial.GaussLucas

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAHighDerivativeDomain
open Polynomial NLAHighDerivativeAlgebra NLATaylorFactorialAlgebra

def normalizedDerivative (p : ℂ[X]) (l : ℕ) : ℂ[X] :=
  NLAComplexPolynomialScale.scaledPolynomial (derivative^[l] p) (derivative^[l] p).leadingCoeff

theorem derivative_natDegree (p : ℂ[X]) (m l : ℕ) (hl : l ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) :
    (derivative^[l] p).natDegree=m-l := by
  apply Nat.le_antisymm (derivative_natDegree_le p m l hDegree.le)
  apply le_natDegree_of_ne_zero
  rw [derivative_top_coeff p m l hl hMonic hDegree]
  exact div_ne_zero (factorialScalar_ne_zero m) (factorialScalar_ne_zero (m-l))

theorem derivative_support (p : ℂ[X]) (m l : ℕ) (hDegree : p.natDegree ≤ m) :
    (derivative^[l] p).degree < ((m-l+1:ℕ):WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (derivative_natDegree_le p m l hDegree) (by omega))

theorem single_derivative_disk (p : ℂ[X]) (hPositive : 0<p.degree) (hNonzero : p.derivative ≠ 0)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) :
    ∀ z : ℂ, p.derivative.IsRoot z → ‖z‖ ≤ 1 := by
  have hSubset : p.rootSet ℂ ⊆ Metric.closedBall (0:ℂ) 1 := by
    intro z hz
    rw [mem_rootSet,coe_aeval_eq_eval] at hz
    simpa only [Metric.mem_closedBall,dist_zero_right] using hDisk z hz.2
  have hHull : convexHull ℝ (p.rootSet ℂ) ⊆ Metric.closedBall (0:ℂ) 1 :=
    convexHull_min hSubset (convex_closedBall (0:ℂ) 1)
  intro z hz
  have hzSet : z∈p.derivative.rootSet ℂ := by
    rw [mem_rootSet,coe_aeval_eq_eval]
    exact ⟨hNonzero,hz⟩
  have hInside := hHull (rootSet_derivative_subset_convexHull_rootSet hPositive hzSet)
  simpa only [Metric.mem_closedBall,dist_zero_right] using hInside

theorem iterate_derivative_disk (p : ℂ[X]) (m : ℕ) (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) :
    ∀ l ≤ m, ∀ z : ℂ, (derivative^[l] p).IsRoot z → ‖z‖ ≤ 1 := by
  intro l
  induction l with
  | zero => simpa only [Function.iterate_zero_apply] using fun _ => hDisk
  | succ l ih =>
    intro hl
    have hPos : 0<(derivative^[l] p).degree := by
      rw [←natDegree_pos_iff_degree_pos,derivative_natDegree p m l (by omega) hMonic hDegree]
      omega
    have hNonzero : (derivative^[l] p).derivative ≠ 0 := by
      simpa only [Function.iterate_succ_apply'] using derivative_ne_zero p m (l+1) hl hMonic hDegree
    simpa only [Function.iterate_succ_apply'] using
      single_derivative_disk (derivative^[l] p) hPos hNonzero (ih (by omega))

theorem normalizedDerivative_monic (p : ℂ[X]) (m l : ℕ) (hl : l ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m) : (normalizedDerivative p l).Monic :=
  NLAComplexPolynomialScale.scaledPolynomial_monic _ (derivative_ne_zero p m l hl hMonic hDegree)

theorem normalizedDerivative_disk (p : ℂ[X]) (m l : ℕ) (hl : l ≤ m)
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1) :
    ∀ z : ℂ, (normalizedDerivative p l).IsRoot z → ‖z‖ ≤ 1 := by
  have hLeading : (derivative^[l] p).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (derivative_ne_zero p m l hl hMonic hDegree)
  intro z hz
  have hEval : (derivative^[l] p).leadingCoeff⁻¹*(derivative^[l] p).eval z=0 := by
    simpa only [IsRoot,normalizedDerivative,NLAComplexPolynomialScale.scaledPolynomial,eval_mul,eval_C] using hz
  have hRoot : (derivative^[l] p).IsRoot z :=
    (mul_eq_zero.mp hEval).resolve_left (inv_ne_zero hLeading)
  exact iterate_derivative_disk p m hMonic hDegree hDisk l hl z hRoot

end NLAHighDerivativeDomain
end
