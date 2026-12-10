module

public import SpectralRegularisation

@[expose] public section

/-! Exact two-coordinate elimination algebra for seed initialization.
The norm statements use the Euclidean induced matrix norm. This reuses
Mathlib's complex norm-square identities and CStarRing.norm_star_mul_self,
with attribution; no new square-root instruction or numerical trust is used.
These are algebraic facts, not yet an executed Hessenberg-reduction theorem.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedPairAlgebra
open Matrix Complex
open scoped Matrix.Norms.L2Operator ComplexConjugate

abbrev PairMatrix := Matrix (Fin 2) (Fin 2) ℂ

def energy (a b : ℂ) : ℝ := Complex.normSq a+Complex.normSq b

def coefficient (a b : ℂ) : PairMatrix := !![conj a,conj b; -b,a]

def adjoint (a b : ℂ) : PairMatrix := !![a,-conj b; b,conj a]

theorem energy_nonnegative (a b : ℂ) : 0 ≤ energy a b :=
  add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)

theorem energy_coe (a b : ℂ) :
    (energy a b:ℂ) = conj a*a+conj b*b := by
  simp only [energy,Complex.ofReal_add,Complex.normSq_eq_conj_mul_self]

theorem energy_positive (a b : ℂ) (h : a ≠ 0 ∨ b ≠ 0) : 0 < energy a b := by
  rcases h with ha | hb
  · exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr ha) (Complex.normSq_nonneg b)
  · exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (Complex.normSq_pos.mpr hb)

theorem coefficient_conjTranspose (a b : ℂ) :
    (coefficient a b)ᴴ = adjoint a b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficient,adjoint,Matrix.conjTranspose_apply]

theorem coefficient_mul_adjoint (a b : ℂ) :
    coefficient a b*adjoint a b = (energy a b:ℂ) • (1:PairMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficient,adjoint,Matrix.mul_apply,Fin.sum_univ_two,energy_coe] <;> ring

theorem adjoint_mul_coefficient (a b : ℂ) :
    adjoint a b*coefficient a b = (energy a b:ℂ) • (1:PairMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coefficient,adjoint,Matrix.mul_apply,Fin.sum_univ_two,energy_coe] <;> ring

theorem coefficient_eliminates (a b : ℂ) :
    coefficient a b *ᵥ ![a,b] = ![(energy a b:ℂ),0] := by
  ext i
  fin_cases i <;>
    simp [coefficient,Matrix.mulVec,dotProduct,Fin.sum_univ_two,energy_coe] <;> ring

theorem coefficient_norm_squared (a b : ℂ) :
    ‖coefficient a b‖^2 = energy a b := by
  calc
    _ = ‖(coefficient a b)ᴴ*coefficient a b‖ := by
      simpa only [pow_two] using
        (Matrix.l2_opNorm_conjTranspose_mul_self (coefficient a b)).symm
    _ = ‖(energy a b:ℂ) • (1:PairMatrix)‖ := by
      rw [coefficient_conjTranspose,adjoint_mul_coefficient]
    _ = energy a b := by
      simp [norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (energy_nonnegative a b)]

theorem adjoint_norm_squared (a b : ℂ) :
    ‖adjoint a b‖^2 = energy a b := by
  rw [← coefficient_conjTranspose]
  change ‖star (coefficient a b)‖^2 = energy a b
  rw [norm_star]
  exact coefficient_norm_squared a b

end NLARootSeedPairAlgebra
end
