module

public import SpectralRegularisation.Implementation.FixedRankMatrixSchemeWork
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log

@[expose] public section

noncomputable section

namespace NLAFixedRankMatrixRecursion

open NLAFixedRankMatrix
open scoped BigOperators

/-- A radix-q row or column index, with its recursion tree made explicit. -/
@[reducible]
def Index (q : ℕ) : ℕ → Type
  | 0 => Fin 1
  | k + 1 => Fin q × Index q k

instance indexFintype (q k : ℕ) : Fintype (Index q k) := by
  induction k with
  | zero => exact inferInstanceAs (Fintype (Fin 1))
  | succ k ih =>
    letI := ih
    exact inferInstanceAs (Fintype (Fin q × Index q k))

instance indexDecidableEq (q k : ℕ) : DecidableEq (Index q k) := Classical.decEq _

theorem card_Index (q k : ℕ) : Fintype.card (Index q k) = q ^ k := by
  induction k with
  | zero =>
    let e : Index q 0 ≃ Fin 1 := Equiv.refl _
    exact (Fintype.card_congr e).trans (Fintype.card_fin 1)
  | succ k ih =>
    change Fintype.card (Fin q × Index q k) = q ^ (k + 1)
    simp [Fintype.card_prod, ih, Nat.pow_succ, Nat.mul_comm]

def blockize {q : ℕ} {I B : Type*} (A : Matrix (Fin q × I) (Fin q × I) B) :
    Matrix (Fin q) (Fin q) (Matrix I I B) := fun i j u v => A (i, u) (j, v)

theorem blockize_mul {q : ℕ} {I B : Type*} [Fintype I] [DecidableEq I] [Ring B]
    (A Bmat : Matrix (Fin q × I) (Fin q × I) B) :
    blockize (A * Bmat) = blockize A * blockize Bmat := by
  ext i j u v
  simp [blockize, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

/-- Mathematical recursive fixed-rank multiplication. The R recursive products
are explicit data shared by the output reconstruction. This definition alone
is not a RAM execution or caching-cost theorem. -/
def multiply {q R : ℕ} {B : Type*} [Ring B] [Algebra ℚ B] (s : Scheme q R) :
    (k : ℕ) → Matrix (Index q k) (Index q k) B →
      Matrix (Index q k) (Index q k) B → Matrix (Index q k) (Index q k) B
  | 0, A, Bmat => fun i j => A i (0 : Fin 1) * Bmat (0 : Fin 1) j
  | k + 1, A, Bmat =>
    let products : Fin R → Matrix (Index q k) (Index q k) B :=
      fun r => multiply s k (leftLinear s r (blockize A)) (rightLinear s r (blockize Bmat))
    fun u v => ∑ r : Fin R, s.c r u.1 v.1 • products r u.2 v.2

theorem multiply_correct {q R : ℕ} {B : Type*} [Ring B] [Algebra ℚ B]
    (s : Scheme q R) (k : ℕ) (A Bmat : Matrix (Index q k) (Index q k) B) :
    multiply s k A Bmat = A * Bmat := by
  induction k with
  | zero =>
    letI : Unique (Index q 0) := inferInstanceAs (Unique (Fin 1))
    ext u v
    change A u (0 : Fin 1) * Bmat (0 : Fin 1) v = ∑ j : Index q 0, A u j * Bmat j v
    rw [Fintype.sum_unique]
    rfl
  | succ k ih =>
    have hBlock : schemeProduct s (blockize A) (blockize Bmat) = blockize (A * Bmat) :=
      (schemeProduct_correct s (blockize A) (blockize Bmat)).trans (blockize_mul A Bmat).symm
    ext u v
    rcases u with ⟨u₁, u₂⟩
    rcases v with ⟨v₁, v₂⟩
    change (∑ r : Fin R, s.c r u₁ v₁ •
      multiply s k (leftLinear s r (blockize A)) (rightLinear s r (blockize Bmat)) u₂ v₂) = _
    simp_rw [ih]
    have h := congrArg (fun M => M u₁ v₁ u₂ v₂) hBlock
    simpa [schemeProduct, blockize, Matrix.sum_apply, Matrix.smul_apply] using h

/-- Explicit radix digits, rather than a chosen finite-type enumeration. -/
def indexEquivFin (q : ℕ) : (k : ℕ) → Index q k ≃ Fin (q ^ k)
  | 0 => Equiv.refl (Fin 1)
  | k + 1 =>
    (Equiv.prodCongr (Equiv.refl (Fin q)) (indexEquivFin q k)).trans
      (finProdFinEquiv.trans (finCongr (by simp [Nat.pow_succ, Nat.mul_comm])))

def radixMultiply {q R : ℕ} {B : Type*} [Ring B] [Algebra ℚ B] (s : Scheme q R)
    (k : ℕ) (A Bmat : Matrix (Fin (q ^ k)) (Fin (q ^ k)) B) :
    Matrix (Fin (q ^ k)) (Fin (q ^ k)) B :=
  (multiply s k (A.submatrix (indexEquivFin q k) (indexEquivFin q k))
    (Bmat.submatrix (indexEquivFin q k) (indexEquivFin q k))).submatrix
      (indexEquivFin q k).symm (indexEquivFin q k).symm

theorem radixMultiply_correct {q R : ℕ} {B : Type*} [Ring B] [Algebra ℚ B]
    (s : Scheme q R) (k : ℕ) (A Bmat : Matrix (Fin (q ^ k)) (Fin (q ^ k)) B) :
    radixMultiply s k A Bmat = A * Bmat := by
  unfold radixMultiply
  rw [multiply_correct, Matrix.submatrix_mul_equiv]
  ext i j
  simp [Matrix.submatrix]

def paddingEquiv (n N : ℕ) (h : n ≤ N) : Fin n ⊕ Fin (N - n) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le h))

def zeroPad {B : Type*} [Zero B] (n N : ℕ) (h : n ≤ N) (A : Matrix (Fin n) (Fin n) B) :
    Matrix (Fin N) (Fin N) B :=
  (Matrix.fromBlocks A 0 0 (0 : Matrix (Fin (N - n)) (Fin (N - n)) B)).submatrix
    (paddingEquiv n N h).symm (paddingEquiv n N h).symm

def crop {B : Type*} (n N : ℕ) (h : n ≤ N) (A : Matrix (Fin N) (Fin N) B) :
    Matrix (Fin n) (Fin n) B :=
  A.submatrix (fun i => paddingEquiv n N h (Sum.inl i)) (fun i => paddingEquiv n N h (Sum.inl i))

theorem crop_zeroPad {B : Type*} [Zero B] (n N : ℕ) (h : n ≤ N)
    (A : Matrix (Fin n) (Fin n) B) : crop n N h (zeroPad n N h A) = A := by
  ext i j
  simp [crop, zeroPad, Matrix.submatrix]

theorem zeroPad_mul {B : Type*} [Ring B] (n N : ℕ) (h : n ≤ N)
    (A Bmat : Matrix (Fin n) (Fin n) B) :
    zeroPad n N h A * zeroPad n N h Bmat = zeroPad n N h (A * Bmat) := by
  unfold zeroPad
  rw [Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply]
  simp

def paddedOrder (q n : ℕ) : ℕ := q ^ Nat.clog q n

theorem le_paddedOrder (q n : ℕ) (hq : 2 ≤ q) : n ≤ paddedOrder q n :=
  Nat.le_pow_clog (by omega) n

theorem paddedOrder_lt (q n : ℕ) (hq : 2 ≤ q) : paddedOrder q n < q * max 1 n := by
  by_cases hn : n ≤ 1
  · simp only [paddedOrder, Nat.clog_of_right_le_one hn, pow_zero, Nat.max_eq_left hn, mul_one]
    omega
  · have hn1 : 1 < n := by omega
    have hk := Nat.clog_pos (by omega : 1 < q) hn1
    have hp := Nat.pow_pred_clog_lt_self (by omega : 1 < q) hn1
    simp only [Nat.pred_eq_sub_one] at hp
    rw [Nat.max_eq_right (by omega : 1 ≤ n)]
    unfold paddedOrder
    rw [show Nat.clog q n = (Nat.clog q n - 1) + 1 by omega, pow_succ]
    nlinarith

/-- Arbitrary dimension, including n=0, with the radix-padding depth derived
from n. This remains a mathematical algorithm, not a uniform RAM trace. -/
def paddedMultiply {q R : ℕ} {B : Type*} [Ring B] [Algebra ℚ B] (s : Scheme q R)
    (hq : 2 ≤ q) (n : ℕ) (A Bmat : Matrix (Fin n) (Fin n) B) : Matrix (Fin n) (Fin n) B :=
  crop n (paddedOrder q n) (le_paddedOrder q n hq)
    (radixMultiply s (Nat.clog q n)
      (zeroPad n (paddedOrder q n) (le_paddedOrder q n hq) A)
      (zeroPad n (paddedOrder q n) (le_paddedOrder q n hq) Bmat))

theorem paddedMultiply_correct {q R : ℕ} {B : Type*} [Ring B] [Algebra ℚ B]
    (s : Scheme q R) (hq : 2 ≤ q) (n : ℕ) (A Bmat : Matrix (Fin n) (Fin n) B) :
    paddedMultiply s hq n A Bmat = A * Bmat := by
  have h : n ≤ q ^ Nat.clog q n := Nat.le_pow_clog (by omega) n
  change crop n (q ^ Nat.clog q n) h
    (radixMultiply s (Nat.clog q n) (zeroPad n (q ^ Nat.clog q n) h A)
      (zeroPad n (q ^ Nat.clog q n) h Bmat)) = A * Bmat
  rw [radixMultiply_correct, zeroPad_mul, crop_zeroPad]

end NLAFixedRankMatrixRecursion
