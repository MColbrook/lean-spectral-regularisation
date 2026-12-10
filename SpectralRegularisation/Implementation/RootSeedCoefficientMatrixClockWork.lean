module

public import SpectralRegularisation.Implementation.RootSeedCoefficientMatrixDataWork
public import SpectralRegularisation.Implementation.RootSeedConjugationMathWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootSeedCoefficientMatrixMachine

theorem coefficientMatrix_clock_bound (n tu ti : ℕ) (C : ℝ) (hC : 0 < C)
    (hU : tu ≤ 150*(n+1)^2)
    (hI : (ti:ℝ) ≤ C*((max 1 n:ℕ):ℝ)^(3:ℕ)) :
    ((17+1+17+1+4+1+tu+1+5+1+
        NLAOrdinaryRectangularProductProgram.clock n n+1+3+1+ti+1+18+1:ℕ):ℝ)
      ≤ (C+500)*((n+1:ℕ):ℝ)^(3:ℕ) := by
  have hProduct : NLAOrdinaryRectangularProductProgram.clock n n ≤ 100*(n+1)^3 := by
    have h := NLARootSeedConjugationMachine.conjugation_clock_bound n
    omega
  have hProductReal : (NLAOrdinaryRectangularProductProgram.clock n n:ℝ) ≤
      100*((n+1:ℕ):ℝ)^(3:ℕ) := by exact_mod_cast hProduct
  have hUpperReal : (tu:ℝ) ≤ 150*((n+1:ℕ):ℝ)^(2:ℕ) := by exact_mod_cast hU
  have hDimension : ((max 1 n:ℕ):ℝ) ≤ ((n+1:ℕ):ℝ) := by
    exact_mod_cast (show max 1 n ≤ n+1 by omega)
  have hPower : (((max 1 n:ℕ):ℝ))^(3:ℕ) ≤ ((n+1:ℕ):ℝ)^(3:ℕ) := by
    gcongr
  have hInverse := hI.trans (mul_le_mul_of_nonneg_left hPower hC.le)
  have hn : (1:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ n+1 by omega)
  have hCubeOne : (1:ℝ) ≤ ((n+1:ℕ):ℝ)^(3:ℕ) := one_le_pow₀ hn
  have hSquareCube : (((n+1:ℕ):ℝ))^(2:ℕ) ≤ ((n+1:ℕ):ℝ)^(3:ℕ) := by
    have hm := mul_le_mul_of_nonneg_right hn (sq_nonneg (((n+1:ℕ):ℝ)))
    nlinarith
  push_cast at hProductReal hUpperReal hInverse hn hCubeOne hSquareCube
  push_cast
  nlinarith

end NLARootSeedCoefficientMatrixMachine
end
