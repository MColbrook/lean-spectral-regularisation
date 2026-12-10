module

/- Summing actual product-tree row calls under the fixed Toom exponent. -/
public import SpectralRegularisation.Implementation.PolynomialRemainderRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialProductTreeRuntime
open NLAPolynomialClientRuntime NLAPolynomialProductTreeLayout

def levelConstant (M : ℕ) : ℝ := multiplicationConstant M*(2:ℝ)^exponent M+55

theorem product_body_bound (M K h : ℕ) (hM : 0 < M) (hh : h < K) :
    (NLAPolynomialProductTreeRootBody.bodyClock (2^M) K h:ℝ) ≤
      levelConstant M*((2:ℝ)^K)^exponent M := by
  let A := nodeCount K (h+1)
  let R := 2^h
  let L := 2^K
  let V : ℝ := (L:ℝ)^exponent M
  have hA : 0 < A := pow_pos (by decide) _
  have hR : 0 < R := pow_pos (by decide) _
  have hL : 0 < L := pow_pos (by decide) _
  have hSize : A*R ≤ L := by
    change 2^(K-(h+1))*2^h ≤ 2^K
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hASize : A ≤ L := (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left A (show 1 ≤ R by omega) : A ≤ A*R).trans hSize
  have hScaled := scaled_power_le M A R L hA hR hSize
  have hAReal : (A:ℝ) ≤ V := (by exact_mod_cast hASize : (A:ℝ) ≤ L).trans (natural_le_power M L (by omega))
  have hOne : 1 ≤ V := Real.one_le_rpow (by exact_mod_cast hL : (1:ℝ) ≤ L)
    (by have h := exponent_ge_one M;linarith)
  have hRoot := NLAToomBackendRuntime.rootClock_le_real_power M (R+1) hM (by omega)
  change (NLAToomRootExecution.rootClock (2^M) (R+1):ℝ) ≤
    multiplicationConstant M*((R+1:ℕ):ℝ)^exponent M at hRoot
  have hPower : ((R+1:ℕ):ℝ)^exponent M ≤ (2:ℝ)^exponent M*(R:ℝ)^exponent M := by
    have h := Real.rpow_le_rpow (by positivity : (0:ℝ) ≤ ((R+1:ℕ):ℝ))
      (by exact_mod_cast (by omega : R+1 ≤ 2*R) : ((R+1:ℕ):ℝ) ≤ 2*(R:ℝ))
      ((by norm_num : (0:ℝ) ≤ 1).trans (exponent_ge_one M))
    simpa only [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : (0:ℝ) ≤ R)] using h
  have hRootBound := hRoot.trans (mul_le_mul_of_nonneg_left hPower (multiplicationConstant_positive M).le)
  have hMul := mul_le_mul_of_nonneg_left hRootBound (Nat.cast_nonneg A : (0:ℝ) ≤ A)
  have hScaledMul := mul_le_mul_of_nonneg_left hScaled
    (show 0 ≤ multiplicationConstant M*(2:ℝ)^exponent M by have h := multiplicationConstant_positive M;positivity)
  have hMain : (A:ℝ)*(NLAToomRootExecution.rootClock (2^M) (R+1):ℝ) ≤
      (multiplicationConstant M*(2:ℝ)^exponent M)*V := by
    nlinarith only [hMul,hScaledMul]
  have hLinear : 15*(A:ℝ)+40 ≤ 55*V := by nlinarith only [hAReal,hOne]
  have hVeq : V = ((2:ℝ)^K)^exponent M := by simp [V,L]
  rw [←hVeq]
  calc
    _ = (A:ℝ)*(NLAToomRootExecution.rootClock (2^M) (R+1):ℝ)+15*(A:ℝ)+40 := by
      simp only [NLAPolynomialProductTreeRootBody.bodyClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      dsimp only [A,R,coefficientCapacity]
      ring
    _ ≤ (multiplicationConstant M*(2:ℝ)^exponent M)*V+55*V := by nlinarith only [hMain,hLinear]
    _ = _ := by unfold levelConstant;ring

theorem product_loop_bound (M K remaining h : ℕ) (hM : 0 < M) (hCount : h+remaining = K) :
    (NLAPolynomialProductTreeRootLoop.loopClock (2^M) K h remaining:ℝ) ≤
      (remaining:ℝ)*(levelConstant M*((2:ℝ)^K)^exponent M+2)+1 := by
  induction remaining generalizing h with
  | zero => simp [NLAPolynomialProductTreeRootLoop.loopClock]
  | succ remaining ih =>
    have hBody := product_body_bound M K h hM (by omega)
    have hTail := ih (h+1) (by omega)
    simp only [NLAPolynomialProductTreeRootLoop.loopClock,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at *
    nlinarith only [hBody,hTail]

theorem product_tree_bound (M m : ℕ) (hM : 0 < M) :
    (NLAPolynomialProductTreeRootExecution.treeClock (2^M) m:ℝ) ≤
      3*(Nat.clog 2 m:ℝ)+27*((2:ℝ)^Nat.clog 2 m)+43+
        (Nat.clog 2 m:ℝ)*(levelConstant M*((2:ℝ)^Nat.clog 2 m)^exponent M+2) := by
  have hLoop := product_loop_bound M (Nat.clog 2 m) (Nat.clog 2 m) 0 hM (by omega)
  simp only [NLAPolynomialProductTreeRootExecution.treeClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_pow] at *
  linarith only [hLoop]

end NLAPolynomialProductTreeRuntime
