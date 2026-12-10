module

/- Coefficientwise contracts matching ordinary-array Toom evaluation and
weighted shifted accumulation. No program-cost conclusion is assumed. -/
public import SpectralRegularisation.Implementation.FixedArityToomWork

@[expose] public section

noncomputable section

namespace NLAToomCoefficientSemantics

open Polynomial NLAFixedArityToom
open scoped BigOperators

theorem blockEvaluation_coeff {k : ℕ} (v : ℂ) (a : Fin k → Polynomial ℂ) (t : ℕ) :
    (blockEvaluation v a).coeff t = ∑ i, v ^ i.val * (a i).coeff t := by
  rw [blockEvaluation, eval_scalar_ofFn]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]

theorem chunk_coeff_lt (p : Polynomial ℂ) (d i t : ℕ) (ht : t < d) :
    (chunk p d i).coeff t = p.coeff (d * i + t) := by
  simp [chunk, ht]

theorem chunk_coeff_ge (p : Polynomial ℂ) (d i t : ℕ) (ht : d ≤ t) :
    (chunk p d i).coeff t = 0 := Polynomial.ofFn_coeff_eq_zero_of_ge _ ht

theorem evaluated_chunks_coeff (p : Polynomial ℂ) (k d t : ℕ) (v : ℂ) (ht : t < d) :
    (blockEvaluation v (fun i : Fin k => chunk p d i.val)).coeff t =
      ∑ i : Fin k, v ^ i.val * p.coeff (d * i.val + t) := by
  rw [blockEvaluation_coeff]
  exact Finset.sum_congr rfl (fun i _ => by rw [chunk_coeff_lt p d i.val t ht])

theorem interpolation_coeff {N : ℕ} (v : Fin N → ℂ) (values : Fin N → Polynomial ℂ)
    (i : Fin N) (t : ℕ) :
    (interpolateVector v values i).coeff t = ∑ j, interpolationWeight v i j * (values j).coeff t := by
  simp only [interpolateVector, Polynomial.finsetSum_coeff, Polynomial.coeff_smul, smul_eq_mul]

theorem joinOuter_coeff {N : ℕ} (d t : ℕ) (a : Fin N → Polynomial ℂ) :
    (joinOuter d (Polynomial.ofFn N a)).coeff t =
      ∑ i, if d * i.val ≤ t then (a i).coeff (t - d * i.val) else 0 := by
  rw [joinOuter_ofFn]
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul']

/-- This is the order used by the array accumulator: for every output block i
and stored point product j, add one weighted shifted polynomial. -/
theorem combineProducts_eq_weighted_shifts (k d : ℕ)
    (values : Fin (2 * k - 1) → Polynomial ℂ) :
    combineProducts k d values = ∑ i, ∑ j,
      interpolationWeight integerNode i j • (X ^ (d * i.val) * values j) := by
  rw [combineProducts, joinOuter_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  rw [interpolateVector, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp [Algebra.smul_def]
  ring

theorem weighted_shift_coeff (α : ℂ) (p : Polynomial ℂ) (shift t : ℕ) :
    (α • (X ^ shift * p)).coeff t = if shift ≤ t then α * p.coeff (t - shift) else 0 := by
  rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow_mul']
  split_ifs <;> simp_all [smul_eq_mul]

theorem combineProducts_coeff (k d t : ℕ) (values : Fin (2 * k - 1) → Polynomial ℂ) :
    (combineProducts k d values).coeff t = ∑ i, ∑ j,
      if d * i.val ≤ t then interpolationWeight integerNode i j *
        (values j).coeff (t - d * i.val) else 0 := by
  rw [combineProducts_eq_weighted_shifts]
  simp only [Polynomial.finsetSum_coeff, weighted_shift_coeff]

theorem chunk_point_product_degree (p q : Polynomial ℂ) (k d : ℕ) (v : ℂ) (hd : 1 ≤ d) :
    (blockEvaluation v (fun i : Fin k => chunk p d i.val) *
      blockEvaluation v (fun i : Fin k => chunk q d i.val)).degree < (2 * d - 1 : ℕ) := by
  let a := blockEvaluation v (fun i : Fin k => chunk p d i.val)
  let b := blockEvaluation v (fun i : Fin k => chunk q d i.val)
  have ha : a.degree < d := blockEvaluation_degree_lt v _ d (fun i => chunk_degree_lt p d i.val)
  have hb : b.degree < d := blockEvaluation_degree_lt v _ d (fun i => chunk_degree_lt q d i.val)
  by_cases ha0 : a = 0
  · change (a * b).degree < _
    rw [ha0, zero_mul]
    exact Batteries.compareOfLessAndEq_eq_lt.mp rfl
  by_cases hb0 : b = 0
  · change (a * b).degree < _
    rw [hb0, mul_zero]
    exact Batteries.compareOfLessAndEq_eq_lt.mp rfl
  have haN : a.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt ha0).mpr ha
  have hbN : b.natDegree < d := (Polynomial.natDegree_lt_iff_degree_lt hb0).mpr hb
  have hN : (a * b).natDegree < 2 * d - 1 := by
    have h : (a * b).natDegree ≤ a.natDegree + b.natDegree := Polynomial.natDegree_mul_le
    omega
  change (a * b).degree < (2 * d - 1 : ℕ)
  exact Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast hN)

end NLAToomCoefficientSemantics
