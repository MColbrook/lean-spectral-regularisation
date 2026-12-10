module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Exact inner blocking for the rectangular product used by Brent--Kung.
The shared range-regrouping proof follows the already reviewed
`NLADenseSkinnyBlockSum.sum_range_blocks`; this generalization works over
any semiring.  There is no execution or operation-count claim in this file. -/

noncomputable section
namespace NLABrentKungBlockProduct
open Matrix

variable {K : Type*} [Semiring K]

def leftBlock {k e : ℕ} (A : Matrix (Fin k) (Fin e) K) (chunk : ℕ) :
    Matrix (Fin k) (Fin k) K :=
  fun i j => if h : chunk*k+j.val < e then A i ⟨chunk*k+j.val,h⟩ else 0

def rightBlock {k e : ℕ} (B : Matrix (Fin e) (Fin k) K) (chunk : ℕ) :
    Matrix (Fin k) (Fin k) K :=
  fun i j => if h : chunk*k+i.val < e then B ⟨chunk*k+i.val,h⟩ j else 0

def contribution {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (chunk : ℕ) : Matrix (Fin k) (Fin k) K :=
  leftBlock A chunk * rightBlock B chunk

def cumulative {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (chunks : ℕ) : Matrix (Fin k) (Fin k) K :=
  fun i j => ∑ chunk ∈ Finset.range chunks, contribution A B chunk i j

def innerTerm {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (i j : Fin k) (t : ℕ) : K :=
  if h : t < e then A i ⟨t,h⟩ * B ⟨t,h⟩ j else 0

theorem sum_range_blocks (k chunks : ℕ) (f : ℕ → K) :
    (∑ t ∈ Finset.range (chunks*k), f t) =
      ∑ chunk ∈ Finset.range chunks, ∑ l ∈ Finset.range k, f (chunk*k+l) := by
  induction chunks with
  | zero => simp
  | succ chunks ih =>
      rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

theorem contribution_entry {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (chunk : ℕ) (i j : Fin k) :
    contribution A B chunk i j =
      ∑ l ∈ Finset.range k, innerTerm A B i j (chunk*k+l) := by
  rw [Finset.sum_range]
  simp only [contribution,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro l hl
  by_cases h : chunk*k+l.val < e <;>
    simp [leftBlock,rightBlock,innerTerm,h]

theorem cumulative_zero {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) : cumulative A B 0 = 0 := by
  ext i j
  simp [cumulative]

theorem cumulative_succ {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (chunks : ℕ) :
    cumulative A B (chunks+1) = cumulative A B chunks + contribution A B chunks := by
  ext i j
  simp [cumulative,Finset.sum_range_succ,Matrix.add_apply]

theorem cumulative_entry {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (chunks : ℕ) (i j : Fin k) :
    cumulative A B chunks i j =
      ∑ t ∈ Finset.range (chunks*k), innerTerm A B i j t := by
  simp only [cumulative]
  simp_rw [contribution_entry]
  exact (sum_range_blocks k chunks (innerTerm A B i j)).symm

theorem innerTerm_sum_eq_product {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (i j : Fin k) (limit : ℕ) (hCover : e ≤ limit) :
    (∑ t ∈ Finset.range limit, innerTerm A B i j t) = (A*B) i j := by
  have hSum : (∑ t ∈ Finset.range e, innerTerm A B i j t) =
      ∑ t ∈ Finset.range limit, innerTerm A B i j t := by
    apply Finset.sum_subset (Finset.range_mono hCover)
    intro t ht hNot
    have hn : ¬t < e := by simpa only [Finset.mem_range] using hNot
    simp [innerTerm,hn]
  rw [←hSum,Finset.sum_range]
  simp [innerTerm,Matrix.mul_apply]

theorem cumulative_complete {k e : ℕ} (A : Matrix (Fin k) (Fin e) K)
    (B : Matrix (Fin e) (Fin k) K) (chunks : ℕ) (hCover : e ≤ chunks*k) :
    cumulative A B chunks = A*B := by
  ext i j
  rw [cumulative_entry]
  exact innerTerm_sum_eq_product A B i j (chunks*k) hCover

end NLABrentKungBlockProduct
