module

/- Summed costs of actual descending remainder levels. The compression
   estimate charges each level near-linearly rather than m independent divisions. -/
public import SpectralRegularisation.Implementation.PolynomialClientRuntimeWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRemainderRuntime
open NLAPolynomialClientRuntime NLAPolynomialMultipointLayout

def levelConstant (M : ℕ) : ℝ := pairConstant M+63

theorem pairConstant_positive (M : ℕ) : 0 < pairConstant M := by
  unfold pairConstant
  have h := divisionConstant_positive M
  positivity

theorem remainder_body_bound (M K a : ℕ) (hM : 0 < M) (ha : a < K) :
    (NLAPolynomialMultipointBody.bodyClock (2^M) K a:ℝ) ≤
      levelConstant M*((K:ℝ)+3)*((2:ℝ)^K)^exponent M := by
  let A := 2^a
  let R := width K (a+1)
  let L := 2^K
  let V : ℝ := (L:ℝ)^exponent M
  have hA : 0 < A := pow_pos (by decide) _
  have hR : 0 < R := width_positive K (a+1)
  have hL : 0 < L := pow_pos (by decide) _
  have hSize : A*R ≤ L := by
    have h := count_width K a (by omega)
    rw [width_succ K a ha] at h
    change A*(2*R) = L at h
    nlinarith only [h,Nat.zero_le (A*R)]
  have hASize : A ≤ L := (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left A (show 1 ≤ R by omega) : A ≤ A*R).trans hSize
  have hRSize : R ≤ L := (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right R (show 1 ≤ A by omega) : R ≤ A*R).trans hSize
  have hScaled := scaled_power_le M A R L hA hR hSize
  have hPower := natural_le_power M L (by omega)
  have hAReal : (A:ℝ) ≤ V := (by exact_mod_cast hASize : (A:ℝ) ≤ L).trans hPower
  have hRReal : (R:ℝ) ≤ V := (by exact_mod_cast hRSize : (R:ℝ) ≤ L).trans hPower
  have hOne : 1 ≤ V := (by exact_mod_cast hL : (1:ℝ) ≤ L).trans hPower
  have hV : 0 ≤ V := by positivity
  have hLog : Nat.clog 2 R ≤ K := Nat.clog_le_of_le_pow hRSize
  have hLogReal : (Nat.clog 2 R:ℝ)+3 ≤ (K:ℝ)+3 := by exact_mod_cast Nat.add_le_add_right hLog 3
  have hPair := pairClock_le M R hM hR
  have hMul := mul_le_mul_of_nonneg_left hPair (Nat.cast_nonneg A : (0:ℝ) ≤ A)
  have hPairScaled : (A:ℝ)*(NLAPolynomialRemainderPairTree.pairClock (2^M) R:ℝ) ≤
      pairConstant M*((K:ℝ)+3)*V := by
    calc
      _ ≤ (A:ℝ)*(pairConstant M*((Nat.clog 2 R:ℝ)+3)*(R:ℝ)^exponent M) := hMul
      _ = pairConstant M*((Nat.clog 2 R:ℝ)+3)*((A:ℝ)*(R:ℝ)^exponent M) := by ring
      _ ≤ pairConstant M*((K:ℝ)+3)*V := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left hLogReal (pairConstant_positive M).le
        · exact hScaled
        · positivity
        · exact mul_nonneg (pairConstant_positive M).le (by positivity)
  have hLinear : 3*(R:ℝ)+13*(A:ℝ)+47 ≤ 63*V := by nlinarith only [hAReal,hRReal,hOne]
  have hDepth : (1:ℝ) ≤ (K:ℝ)+3 := by have h : (0:ℝ) ≤ K := Nat.cast_nonneg _;linarith
  have hScale := mul_le_mul_of_nonneg_right hDepth (show 0 ≤ 63*V by positivity)
  have hVeq : V = ((2:ℝ)^K)^exponent M := by simp [V,L]
  rw [←hVeq]
  calc
    _ = (A:ℝ)*(NLAPolynomialRemainderPairTree.pairClock (2^M) R:ℝ)+3*(R:ℝ)+13*(A:ℝ)+47 := by
      simp only [NLAPolynomialMultipointBody.bodyClock,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
      dsimp only [A,R]
      ring
    _ ≤ pairConstant M*((K:ℝ)+3)*V+63*V := by nlinarith only [hPairScaled,hLinear]
    _ ≤ _ := by unfold levelConstant;nlinarith only [hScale]

theorem remainder_loop_bound (M K remaining a : ℕ) (hM : 0 < M) (hCount : a+remaining = K) :
    (NLAPolynomialMultipointLoop.loopClock (2^M) K a remaining:ℝ) ≤
      (remaining:ℝ)*(levelConstant M*((K:ℝ)+3)*((2:ℝ)^K)^exponent M+2)+1 := by
  induction remaining generalizing a with
  | zero => simp [NLAPolynomialMultipointLoop.loopClock]
  | succ remaining ih =>
    have hBody := remainder_body_bound M K a hM (by omega)
    have hTail := ih (a+1) (by omega)
    simp only [NLAPolynomialMultipointLoop.loopClock,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] at *
    nlinarith only [hBody,hTail]

end NLAPolynomialRemainderRuntime
