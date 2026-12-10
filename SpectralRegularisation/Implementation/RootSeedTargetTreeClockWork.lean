module

public import SpectralRegularisation.Implementation.PolynomialProductTreeRuntimeWork
public import SpectralRegularisation.Implementation.RootRealDyadicCountMathWork

@[expose] public section

/-! Cubic charge for the actual radix-two target-product tree. This uses
the existing attributed Toom/product-tree runtime proof at fixedM=1;
the single final target tree therefore fits the seed's cubic overhead. -/
noncomputable section
set_option autoImplicit false
namespace NLARootSeedTargetTreeClock
open NLAPolynomialProductTreeRuntime NLAPolynomialClientRuntime NLAFixedArityToom

def treeCoefficient : ℝ := 4*levelConstant 1+128

theorem treeCoefficient_positive : 0 < treeCoefficient := by
  have h := multiplicationConstant_positive 1
  unfold treeCoefficient levelConstant
  positivity

theorem tree_depth_le_dimension (n : ℕ) : Nat.clog 2 n ≤ n := by
  have hReal := NLARootRealDyadicCount.nat_le_two_pow n
  have hNat : n ≤ 2^n := by exact_mod_cast hReal
  exact Nat.clog_le_of_le_pow hNat

theorem tree_padded_le (n : ℕ) (hn : 0 < n) : 2^Nat.clog 2 n ≤ 2*n := by
  have h := paddedCount_lt_radix_mul 2 n (by decide)
  have hBound : paddedCount 2 n < 2*n := by
    simpa only [Nat.max_eq_right (show 1 ≤ n by omega)] using h
  exact hBound.le

theorem target_tree_cubic (n : ℕ) (hn : 2 ≤ n) :
    (NLAPolynomialProductTreeRootExecution.treeClock 2 n:ℝ) ≤ treeCoefficient*(n:ℝ)^3 := by
  have hTree := product_tree_bound 1 n (by decide)
  norm_num [NLAPolynomialClientRuntime.exponent,Real.rpow_two] at hTree
  have hK : (Nat.clog 2 n:ℝ) ≤ (n:ℝ) := by exact_mod_cast tree_depth_le_dimension n
  have hP : (2:ℝ)^(Nat.clog 2 n) ≤ 2*(n:ℝ) := by
    exact_mod_cast tree_padded_le n (by omega)
  have hN : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hK0 : (0:ℝ) ≤ (Nat.clog 2 n:ℝ) := Nat.cast_nonneg _
  have hC : 0 ≤ levelConstant 1 := by
    have h := multiplicationConstant_positive 1
    unfold levelConstant
    positivity
  have hSq : ((2:ℝ)^Nat.clog 2 n)^2 ≤ (2*(n:ℝ))^2 :=
    pow_le_pow_left₀ (by positivity) hP 2
  have hMul := mul_le_mul_of_nonneg_left hSq hC
  have hInside : levelConstant 1*((2:ℝ)^Nat.clog 2 n)^2+2 ≤
      4*levelConstant 1*(n:ℝ)^2+2 := by nlinarith only [hMul]
  have hProd := mul_le_mul hK hInside (by positivity)
    (by positivity : (0:ℝ) ≤ (n:ℝ))
  have hCube : (n:ℝ) ≤ (n:ℝ)^3 := by
    simpa only [pow_one] using pow_le_pow_right₀ hN (by decide : 1 ≤ 3)
  have hCubeOne : (1:ℝ) ≤ (n:ℝ)^3 := one_le_pow₀ hN
  unfold treeCoefficient
  nlinarith only [hTree,hProd,hK,hP,hCube,hCubeOne]

end NLARootSeedTargetTreeClock
end
