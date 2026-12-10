module

/- Remainder descent semantics for the actual product tree. Duplicated points
   need no special case, and padded polynomial1 has zero remainder. -/
public import SpectralRegularisation.Implementation.PolynomialProductTreeProductWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRemainderTreeAlgebra
open Polynomial NLAPolynomialProductTreeAlgebra NLAPolynomialProductTreeLeaf

def nodeRemainder (p : Polynomial ℂ) (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) : Polynomial ℂ :=
  p %ₘ nodePolynomial m points h j

theorem nested_remainder (p parent child : Polynomial ℂ) (hChild : child.Monic) (hDvd : child ∣ parent) :
    (p %ₘ parent) %ₘ child = p %ₘ child := by
  exact modByMonic_eq_of_dvd_sub hChild (hDvd.trans (dvd_modByMonic_sub p parent))

theorem nodeRemainder_left (p : Polynomial ℂ) (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    nodeRemainder p m points (h+1) j %ₘ nodePolynomial m points h (2*j) =
      nodeRemainder p m points h (2*j) := by
  exact nested_remainder p _ _ (nodePolynomial_monic m points h (2*j)) (left_child_dvd m points h j)

theorem nodeRemainder_right (p : Polynomial ℂ) (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    nodeRemainder p m points (h+1) j %ₘ nodePolynomial m points h (2*j+1) =
      nodeRemainder p m points h (2*j+1) := by
  exact nested_remainder p _ _ (nodePolynomial_monic m points h (2*j+1)) (right_child_dvd m points h j)

theorem nodeRemainder_degree (p : Polynomial ℂ) (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    (nodeRemainder p m points h j).degree < ((2^h : ℕ) : WithBot ℕ) := by
  have hRem := degree_modByMonic_lt p (nodePolynomial_monic m points h j)
  have hNode : (nodePolynomial m points h j).degree ≤ ((2^h : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans (by exact_mod_cast nodePolynomial_natDegree m points h j)
  exact hRem.trans_le hNode

theorem initial_remainder_support (p : Polynomial ℂ) (m K N : ℕ) (points : ℕ → ℂ)
    (hp : p.degree < (N : WithBot ℕ)) :
    (nodeRemainder p m points K 0).degree < ((min N (2^K) : ℕ) : WithBot ℕ) := by
  have hN : (nodeRemainder p m points K 0).degree < (N : WithBot ℕ) := degree_modByMonic_le_left.trans_lt hp
  have hL := nodeRemainder_degree p m points K 0
  by_cases h : N ≤ 2^K
  · simpa only [min_eq_left h] using hN
  · simpa only [min_eq_right (by omega : 2^K ≤ N)] using hL

theorem nodeRemainder_leaf_value (p : Polynomial ℂ) (m : ℕ) (points : ℕ → ℂ) (j : ℕ) (hj : j < m) :
    (nodeRemainder p m points 0 j).coeff 0 = p.eval (points j) := by
  simp [nodeRemainder,nodePolynomial,leafPolynomial,hj,modByMonic_X_sub_C_eq_C_eval]

theorem nodeRemainder_padding (p : Polynomial ℂ) (m : ℕ) (points : ℕ → ℂ) (j : ℕ) (hj : m ≤ j) :
    nodeRemainder p m points 0 j = 0 := by
  simp [nodeRemainder,padded_leaf m points j hj]

end NLAPolynomialRemainderTreeAlgebra
