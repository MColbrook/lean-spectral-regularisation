module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section

noncomputable section

namespace NLAFixedRankMatrix

open scoped BigOperators

/-- One fixed exact rational bilinear matrix-multiplication scheme. The output
coefficient is indexed by (row,column), after any external tensor transpose.
Neither the block arity nor rank depends on the input matrix dimension. -/
structure Scheme (q R : ℕ) where
  a : Fin R → Fin q → Fin q → ℚ
  b : Fin R → Fin q → Fin q → ℚ
  c : Fin R → Fin q → Fin q → ℚ
  tensor_eq : ∀ i j k l u v,
    (if j = k ∧ l = v ∧ u = i then (1 : ℚ) else 0) =
      ∑ r : Fin R, a r i j * b r k l * c r u v

variable {q R : ℕ}

def leftLinear {B : Type*} [Ring B] [Algebra ℚ B] (s : Scheme q R)
    (r : Fin R) (A : Matrix (Fin q) (Fin q) B) : B :=
  ∑ i : Fin q, ∑ j : Fin q, s.a r i j • A i j

def rightLinear {B : Type*} [Ring B] [Algebra ℚ B] (s : Scheme q R)
    (r : Fin R) (Bmat : Matrix (Fin q) (Fin q) B) : B :=
  ∑ k : Fin q, ∑ l : Fin q, s.b r k l • Bmat k l

def schemeProduct {B : Type*} [Ring B] [Algebra ℚ B] (s : Scheme q R)
    (A Bmat : Matrix (Fin q) (Fin q) B) : Matrix (Fin q) (Fin q) B :=
  fun u v => ∑ r : Fin R, s.c r u v • (leftLinear s r A * rightLinear s r Bmat)

theorem coefficient_identity (s : Scheme q R) (i j k l u v : Fin q) :
    (∑ r : Fin R, s.c r u v * (s.a r i j * s.b r k l)) =
      if j = k ∧ l = v ∧ u = i then (1 : ℚ) else 0 := by
  rw [s.tensor_eq]
  apply Finset.sum_congr rfl
  intro r hr
  ring

theorem schemeProduct_correct {B : Type*} [Ring B] [Algebra ℚ B]
    (s : Scheme q R) (A Bmat : Matrix (Fin q) (Fin q) B) :
    schemeProduct s A Bmat = A * Bmat := by
  ext u v
  change (∑ r : Fin R, s.c r u v •
    ((∑ i : Fin q, ∑ j : Fin q, s.a r i j • A i j) *
      (∑ k : Fin q, ∑ l : Fin q, s.b r k l • Bmat k l))) = _
  have hExpand : (∑ r : Fin R, s.c r u v •
      ((∑ i : Fin q, ∑ j : Fin q, s.a r i j • A i j) *
        (∑ k : Fin q, ∑ l : Fin q, s.b r k l • Bmat k l))) =
      ∑ i : Fin q, ∑ j : Fin q, ∑ k : Fin q, ∑ l : Fin q,
        (∑ r : Fin R, s.c r u v * (s.a r i j * s.b r k l)) • (A i j * Bmat k l) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      smul_smul, Finset.smul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l hl
    simp only [smul_smul]
    rw [← Finset.sum_smul]
  rw [hExpand]
  simp_rw [coefficient_identity]
  simp [ite_and, Matrix.mul_apply]

end NLAFixedRankMatrix
