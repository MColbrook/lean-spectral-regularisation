module


public import SpectralRegularisation.Implementation.RootAssemblyPaddedBasisQuotientWork
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootAssemblyPaddedBasis
open Matrix
variable {m d : ℕ} {R : Type*} [Field R]

/-- Every diagonal divisor is one. All other divisors are the physical
spectral differences; this lets a single ordinary array-division loop
run over every entry, including off-block zero numerators. -/
def squareDivisor {I : Type*} [DecidableEq I] (s : I → R) (i j : I) := (s j - s i) + if i=j then 1 else 0

theorem square_divisor_ne_zero {I : Type*} [DecidableEq I] {s : I → R}
    (separated : Function.Injective s) (i j : I) : squareDivisor s i j≠0 := by
  by_cases same : i=j
  · subst j
    simp [squareDivisor]
  · have ne : s j ≠ s i := fun h => same (separated h).symm
    simpa [squareDivisor,same] using sub_ne_zero.mpr ne

theorem square_divisor_formula {I : Type*} [DecidableEq I] [Fintype I] (s : I → R) :
    let ones : Matrix I I R := fun _ _=>1
    ones * diagonal s - diagonal s * ones + 1 = squareDivisor s := by
  intro ones
  ext i j
  change (ones * diagonal s) i j - (diagonal s * ones) i j + (1 : Matrix I I R) i j = _
  rw [Matrix.mul_diagonal s ones i j, Matrix.diagonal_mul s ones i j]
  simp [ones,squareDivisor,Matrix.one_apply]

theorem square_divide_coupling (s : Fin m ⊕ Fin d → R) (C : Matrix (Fin m) (Fin d) R) :
    (fun i j => coupling C i j / squareDivisor s i j) = crossQuotient s (coupling C) := by
  funext i j
  cases i with
  | inl a =>
    cases j with
    | inl b => simp [coupling,fromBlocks,crossQuotient]
    | inr b => simp [coupling,fromBlocks,crossQuotient,squareDivisor]
  | inr a =>
    cases j <;> simp [coupling,fromBlocks,crossQuotient]

end NLARootAssemblyPaddedBasis
end
