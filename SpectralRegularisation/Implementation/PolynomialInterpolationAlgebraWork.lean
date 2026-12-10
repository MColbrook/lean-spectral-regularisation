module

/- Ordinary-node interpolation identities used by the forthcoming array program.
   The Lagrange formulas and uniqueness theorem are Mathlib's, authored by
   Kenny Lau and Wrenna Robson. No interpolation or denominator table is assumed.
   This file is algebra only; it makes no RAM execution or runtime claim. -/
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

noncomputable section
namespace NLAPolynomialInterpolationAlgebra
open Polynomial
variable {K : Type*} [Field K]

def pointProduct (m : ℕ) (points : ℕ → K) : K[X] :=
  Lagrange.nodal (Finset.range m) points

def interpolant (m : ℕ) (points values : ℕ → K) : K[X] :=
  Lagrange.interpolate (Finset.range m) points values

def nodeWeight (m : ℕ) (points values : ℕ → K) (i : ℕ) : K :=
  values i / (pointProduct m points).derivative.eval (points i)

def weightedProduct (s : Finset ℕ) (points weights : ℕ → K) : K[X] :=
  ∑ i ∈ s, C (weights i) * Lagrange.nodal (s.erase i) points

theorem pointProduct_eq (m : ℕ) (points : ℕ → K) :
    pointProduct m points = ∏ i ∈ Finset.range m, (X-C (points i)) := rfl

theorem derivative_eval_ne_zero (m : ℕ) (points : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) (i : ℕ) (hi : i < m) :
    (pointProduct m points).derivative.eval (points i) ≠ 0 := by
  have h := Lagrange.nodalWeight_ne_zero hDistinct (Finset.mem_range.mpr hi)
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_range.mpr hi)] at h
  exact fun hz => h (by simpa [pointProduct, hz])

theorem nodeWeight_eq (m : ℕ) (points values : ℕ → K) (i : ℕ) (hi : i < m) :
    nodeWeight m points values i =
      Lagrange.nodalWeight (Finset.range m) points i * values i := by
  rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_range.mpr hi)]
  simp only [nodeWeight, pointProduct, div_eq_mul_inv, mul_comm]

theorem weightedProduct_empty (points weights : ℕ → K) :
    weightedProduct ∅ points weights = 0 := by simp [weightedProduct]

theorem weightedProduct_singleton (points weights : ℕ → K) (i : ℕ) :
    weightedProduct {i} points weights = C (weights i) := by simp [weightedProduct]

theorem interpolant_eq_weightedProduct (m : ℕ) (points values : ℕ → K) :
    interpolant m points values =
      weightedProduct (Finset.range m) points (nodeWeight m points values) := by
  rw [interpolant, Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
  unfold weightedProduct
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Lagrange.nodal_erase_eq_nodal_div hi]
  rw [nodeWeight_eq m points values i (Finset.mem_range.mp hi), C_mul]
  ring

theorem interpolant_eval (m : ℕ) (points values : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) (i : ℕ) (hi : i < m) :
    (interpolant m points values).eval (points i) = values i := by
  exact Lagrange.eval_interpolate_at_node values hDistinct (Finset.mem_range.mpr hi)

theorem interpolant_degree (m : ℕ) (points values : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) :
    (interpolant m points values).degree < (m : WithBot ℕ) := by
  simpa only [interpolant, Finset.card_range] using
    Lagrange.degree_interpolate_lt values hDistinct

theorem interpolant_unique (m : ℕ) (points values : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) (p : K[X])
    (hDegree : p.degree < (m : WithBot ℕ))
    (hValues : ∀ i < m, p.eval (points i) = values i) :
    p = interpolant m points values := by
  apply Lagrange.eq_interpolate_of_eval_eq values hDistinct
  · simpa only [Finset.card_range] using hDegree
  · intro i hi
    exact hValues i (Finset.mem_range.mp hi)

theorem reconstruct (m : ℕ) (points : ℕ → K)
    (hDistinct : Set.InjOn points (Finset.range m)) (p : K[X])
    (hDegree : p.degree < (m : WithBot ℕ)) :
    interpolant m points (fun i => p.eval (points i)) = p := by
  exact (interpolant_unique m points _ hDistinct p hDegree (fun _ _ => rfl)).symm

theorem interpolant_zero (points values : ℕ → K) : interpolant 0 points values = 0 := by
  simp [interpolant]

theorem interpolant_one (points values : ℕ → K) :
    interpolant 1 points values = C (values 0) := by
  simp [interpolant]

end NLAPolynomialInterpolationAlgebra
