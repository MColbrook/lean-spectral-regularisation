module

/- Rational integer-node interpolation weights. All coefficients here depend
only on the fixed algorithm radix, so they may be finite rational literals. -/
public import SpectralRegularisation.Implementation.FixedArityToomWork

@[expose] public section

noncomputable section

namespace NLAToomRationalWeights

open Polynomial NLAFixedArityToom
open scoped BigOperators

def rationalNode {N : ℕ} (i : Fin N) : ℚ := i.val

def rationalWeight {N : ℕ} (i j : Fin N) : ℚ :=
  (Lagrange.basis Finset.univ rationalNode j).coeff i.val

theorem rationalNode_cast {N : ℕ} (i : Fin N) :
    (rationalNode i : ℂ) = integerNode i := by
  simp [rationalNode, integerNode]

theorem basis_map {N : ℕ} (j : Fin N) :
    (Lagrange.basis Finset.univ rationalNode j).map (Rat.castHom ℂ) =
      Lagrange.basis Finset.univ integerNode j := by
  simp [Lagrange.basis, Lagrange.basisDivisor, rationalNode, integerNode,
    Polynomial.map_prod, Polynomial.map_mul, Polynomial.map_sub]

theorem rationalWeight_cast {N : ℕ} (i j : Fin N) :
    (rationalWeight i j : ℂ) = interpolationWeight integerNode i j := by
  have h := congrArg (fun p : Polynomial ℂ => p.coeff i.val) (basis_map j)
  simpa [rationalWeight, interpolationWeight] using h

def linearWeight (N t : ℕ) : ℚ :=
  if hi : t / N < N then
    if hj : t % N < N then rationalWeight ⟨t / N, hi⟩ ⟨t % N, hj⟩ else 0
  else 0

theorem linearWeight_pair {N : ℕ} (i j : Fin N) :
    linearWeight N (N * i.val + j.val) = rationalWeight i j := by
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i.val) i.isLt
  have hDiv : (N * i.val + j.val) / N = i.val := by
    rw [Nat.mul_add_div hN]
    simp [Nat.div_eq_of_lt j.isLt]
  have hMod : (N * i.val + j.val) % N = j.val := by
    simp [Nat.add_mod, Nat.mod_eq_of_lt j.isLt]
  simp [linearWeight, hDiv, hMod, i.isLt, j.isLt]

theorem linearWeight_pair_cast {N : ℕ} (i j : Fin N) :
    (linearWeight N (N * i.val + j.val) : ℂ) = interpolationWeight integerNode i j := by
  rw [linearWeight_pair, rationalWeight_cast]

end NLAToomRationalWeights
