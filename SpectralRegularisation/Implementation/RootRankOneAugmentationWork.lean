module

public import SpectralRegularisation
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Exact last-row/last-column augmentation for a proposed rank-one update.
The supplied row y is already conjugated in the reference coordinates;
it is multiplied as stored. These pure identities include zero ranks. -/
noncomputable section
set_option autoImplicit false
namespace NLARootRankOneAugmentation
open DeterministicSpectralRegularisation Matrix

def augmentR {n k : ℕ} (R : Matrix (Fin n) (Fin k) ℂ)
    (x : Fin n → ℂ) : Matrix (Fin n) (Fin (k+1)) ℂ :=
  fun row col => Fin.lastCases (x row) (fun j : Fin k => R row j) col

def augmentL {n k : ℕ} (L : Matrix (Fin k) (Fin n) ℂ)
    (y : Fin n → ℂ) : Matrix (Fin (k+1)) (Fin n) ℂ :=
  fun row col => Fin.lastCases (y col) (fun i : Fin k => L i col) row

def augmentK {k : ℕ} (K : CMatrix k) : CMatrix (k+1) :=
  fun row col => Fin.lastCases
    (Fin.lastCases 1 (fun _ : Fin k => 0) col)
    (fun i : Fin k => Fin.lastCases 0 (fun j : Fin k => K i j) col) row

theorem augmentKL_top {n k : ℕ} (K : CMatrix k)
    (L : Matrix (Fin k) (Fin n) ℂ) (y : Fin n → ℂ) (i : Fin k) (col : Fin n) :
    (augmentK K*augmentL L y) i.castSucc col=(K*L) i col := by
  classical
  change (∑j : Fin (k+1), augmentK K i.castSucc j*augmentL L y j col)=
    ∑j : Fin k, K i j*L j col
  rw [Fin.sum_univ_castSucc]
  simp [augmentK,augmentL]

theorem augmentKL_last {n k : ℕ} (K : CMatrix k)
    (L : Matrix (Fin k) (Fin n) ℂ) (y : Fin n → ℂ) (col : Fin n) :
    (augmentK K*augmentL L y) (Fin.last k) col=y col := by
  classical
  change (∑j : Fin (k+1), augmentK K (Fin.last k) j*augmentL L y j col)=_
  rw [Fin.sum_univ_castSucc]
  simp [augmentK,augmentL]

theorem augmented_product {n k : ℕ} (K : CMatrix k)
    (L : Matrix (Fin k) (Fin n) ℂ) (R : Matrix (Fin n) (Fin k) ℂ)
    (x y : Fin n → ℂ) :
    augmentR R x*(augmentK K*augmentL L y)=R*(K*L)+outerProduct x (fun j => star (y j)) := by
  classical
  ext row col
  simp only [Matrix.add_apply,outerProduct,star_star]
  change (∑i : Fin (k+1), augmentR R x row i*(augmentK K*augmentL L y) i col)=
    (∑i : Fin k, R row i*(K*L) i col)+x row*y col
  rw [Fin.sum_univ_castSucc]
  simp only [augmentKL_top,augmentKL_last]
  simp [augmentR]

theorem augmented_add {n k : ℕ} (D : CMatrix n) (K : CMatrix k)
    (L : Matrix (Fin k) (Fin n) ℂ) (R : Matrix (Fin n) (Fin k) ℂ)
    (x y : Fin n → ℂ) :
    D+augmentR R x*(augmentK K*augmentL L y)=
      (D+R*(K*L))+outerProduct x (fun j => star (y j)) := by
  rw [augmented_product]
  ext i j
  simp [outerProduct,Matrix.add_apply,add_assoc]

theorem augmented_pencil {n k : ℕ} (D : CMatrix n) (K : CMatrix k)
    (L : Matrix (Fin k) (Fin n) ℂ) (R : Matrix (Fin n) (Fin k) ℂ)
    (x y : Fin n → ℂ) (t : ℂ) :
    ((D+R*(K*L))+t • outerProduct x (fun j => star (y j))).charpoly=
      (D+R*(K*L)).charpoly-Polynomial.C t*
        ((D+R*(K*L)).charpoly-
          (D+augmentR R x*(augmentK K*augmentL L y)).charpoly) := by
  rw [charpoly_rankOne_affine,rankOnePencilCoefficient,
    ← augmented_add D K L R x y]

end NLARootRankOneAugmentation
end
