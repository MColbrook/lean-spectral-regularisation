module

/- Exact original-point product at the padded root. Repeated points retain
   multiplicity; padding contributes polynomial1, including the empty input. -/
public import SpectralRegularisation.Implementation.PolynomialProductTreeAlgebraWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTreeProduct
open Polynomial NLAPolynomialProductTreeAlgebra NLAPolynomialProductTreeLeaf

def pointProduct (m : ℕ) (points : ℕ → ℂ) : Polynomial ℂ :=
  ∏ i ∈ Finset.range m, (X-C (points i))

theorem nodePolynomial_eq_product (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    nodePolynomial m points h j =
      ∏ i ∈ Finset.range (2^h), leafPolynomial (decide (j*2^h+i < m)) (points (j*2^h+i)) := by
  induction h generalizing j with
  | zero => simp [nodePolynomial]
  | succ h ih =>
    rw [nodePolynomial_succ,ih (2*j),ih (2*j+1)]
    have hPow : 2^(h+1) = 2^h+2^h := by rw [pow_succ];omega
    rw [hPow,Finset.prod_range_add]
    apply congrArg₂ (fun a b : Polynomial ℂ => a*b)
    · apply Finset.prod_congr rfl
      intro i hi
      rw [show (2*j)*2^h+i = j*(2^h+2^h)+i by ring]
    · apply Finset.prod_congr rfl
      intro i hi
      rw [show (2*j+1)*2^h+i = j*(2^h+2^h)+(2^h+i) by ring]

theorem root_eq_pointProduct (m K : ℕ) (points : ℕ → ℂ) (hm : m ≤ 2^K) :
    nodePolynomial m points K 0 = pointProduct m points := by
  rw [nodePolynomial_eq_product]
  simp only [Nat.zero_mul,Nat.zero_add]
  have hSmall : (∏ i ∈ Finset.range m,leafPolynomial (decide (i<m)) (points i)) =
      ∏ i ∈ Finset.range (2^K),leafPolynomial (decide (i<m)) (points i) := by
    apply Finset.prod_subset (Finset.range_mono hm)
    intro i hi hNot
    have hmi : m ≤ i := by simpa only [Finset.mem_range,not_lt] using hNot
    simp [leafPolynomial,show ¬i<m by omega]
  rw [←hSmall]
  apply Finset.prod_congr rfl
  intro i hi
  simp [leafPolynomial,Finset.mem_range.mp hi]

theorem pointProduct_monic (m : ℕ) (points : ℕ → ℂ) : (pointProduct m points).Monic := by
  apply monic_prod_of_monic
  intro i hi
  exact monic_X_sub_C _

theorem pointProduct_natDegree (m : ℕ) (points : ℕ → ℂ) : (pointProduct m points).natDegree = m := by
  induction m with
  | zero => simp [pointProduct]
  | succ m ih =>
    have hP := (pointProduct_monic m points).ne_zero
    have hQ := (monic_X_sub_C (points m)).ne_zero
    rw [pointProduct,Finset.prod_range_succ]
    change (pointProduct m points*(X-C (points m))).natDegree = m+1
    rw [natDegree_mul hP hQ]
    rw [natDegree_X_sub_C,ih]

end NLAPolynomialProductTreeProduct
