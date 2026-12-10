module

/- Balanced polynomial rows, including repeated original points and padding1.
   These identities provide the degree/monicity guards of actual level calls. -/
public import SpectralRegularisation.Implementation.PolynomialProductTreeLeafWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTreeAlgebra
open Polynomial NLAPolynomialProductTreeLeaf

def nodePolynomial (m : ℕ) (points : ℕ → ℂ) : ℕ → ℕ → Polynomial ℂ
  | 0,j => leafPolynomial (decide (j < m)) (points j)
  | h+1,j => nodePolynomial m points h (2*j)*nodePolynomial m points h (2*j+1)

theorem nodePolynomial_zero (m : ℕ) (points : ℕ → ℂ) (j : ℕ) :
    nodePolynomial m points 0 j = leafPolynomial (decide (j < m)) (points j) := rfl

theorem nodePolynomial_succ (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    nodePolynomial m points (h+1) j = nodePolynomial m points h (2*j)*nodePolynomial m points h (2*j+1) := rfl

theorem nodePolynomial_monic (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    (nodePolynomial m points h j).Monic := by
  induction h generalizing j with
  | zero =>
    simp only [nodePolynomial,leafPolynomial]
    split
    · exact monic_X_sub_C _
    · exact monic_one
  | succ h ih => exact (ih (2*j)).mul (ih (2*j+1))

theorem nodePolynomial_natDegree (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    (nodePolynomial m points h j).natDegree ≤ 2^h := by
  induction h generalizing j with
  | zero => simp [nodePolynomial,leafPolynomial];split <;> simp
  | succ h ih =>
    change (nodePolynomial m points h (2*j)*nodePolynomial m points h (2*j+1)).natDegree ≤ _
    calc
      _ ≤ (nodePolynomial m points h (2*j)).natDegree+(nodePolynomial m points h (2*j+1)).natDegree := natDegree_mul_le
      _ ≤ 2^h+2^h := Nat.add_le_add (ih (2*j)) (ih (2*j+1))
      _ = 2^(h+1) := by rw [pow_succ];omega

theorem nodePolynomial_degree (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    (nodePolynomial m points h j).degree < ((2^h+1 : ℕ) : WithBot ℕ) := by
  apply degree_le_natDegree.trans_lt
  exact_mod_cast (show (nodePolynomial m points h j).natDegree < 2^h+1 from
    Nat.lt_succ_of_le (nodePolynomial_natDegree m points h j))

theorem parent_capacity (h : ℕ) : 2*(2^h+1)-1 = 2^(h+1)+1 := by
  rw [pow_succ]
  omega

theorem left_child_dvd (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    nodePolynomial m points h (2*j) ∣ nodePolynomial m points (h+1) j := by
  exact dvd_mul_right _ _

theorem right_child_dvd (m : ℕ) (points : ℕ → ℂ) (h j : ℕ) :
    nodePolynomial m points h (2*j+1) ∣ nodePolynomial m points (h+1) j := by
  exact dvd_mul_left _ _

theorem active_leaf_eval (m : ℕ) (points : ℕ → ℂ) (j : ℕ) (hj : j < m) :
    (nodePolynomial m points 0 j).eval (points j) = 0 := by
  simp [nodePolynomial,leafPolynomial,hj]

theorem padded_leaf (m : ℕ) (points : ℕ → ℂ) (j : ℕ) (hj : m ≤ j) :
    nodePolynomial m points 0 j = 1 := by
  simp [nodePolynomial,leafPolynomial,show ¬j<m by omega]

end NLAPolynomialProductTreeAlgebra
