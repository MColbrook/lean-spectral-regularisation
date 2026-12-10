module

/- A derived coefficient-independent clock for bounded ordinary remainder calls.
   No timing certificate or product result is required from the caller. -/
public import SpectralRegularisation.Implementation.PolynomialRemainderNodeBoundsWork

@[expose] public section

noncomputable section
namespace NLAPolynomialRemainderUniformClock
open NLAPolynomialRemainderNodeCalls NLAPolynomialRemainderNodeBounds

def productClockBound (k U : ℕ) : ℕ :=
  NLAToomProductBackend.rootConstant k*(2*k-1)^(Nat.clog k (2*U))

def uniformDivisionClock (k U : ℕ) : ℕ :=
  let A := productClockBound k U
  Nat.clog 2 U*(2*A+96*U+102)+2*A+276*U+3*Nat.clog 2 U+366

theorem divisionClock_le_uniform (k N Uq d U : ℕ) (hk : 2 ≤ k)
    (hN : N ≤ U) (hQ : Uq ≤ U) (hDegree : d+1 ≤ Uq) :
    divisionClock k N Uq d ≤ uniformDivisionClock k U := by
  let P := workCapacity N d
  let K := Nat.clog 2 (max (d+1) (N-d))
  let A := productClockBound k U
  have hPositive : 1 ≤ U := by omega
  have hM : d+1 ≤ U := hDegree.trans hQ
  have hL : N-d ≤ U := (Nat.sub_le N d).trans hN
  have hMax : max (d+1) (N-d) ≤ U := max_le hM hL
  have hK : K ≤ Nat.clog 2 U := Nat.clog_mono_right 2 hMax
  have hP : P ≤ 2*U :=
    (workCapacity_upper N d).le.trans (Nat.mul_le_mul_left 2 (max_le hPositive hMax))
  have hRoot : NLAToomRootExecution.rootClock k P ≤ A := by
    apply (NLAToomProductBackend.rootClock_le_leaf_count k P hk).trans
    apply Nat.mul_le_mul_left
    exact Nat.pow_le_pow_right (by omega : 1 ≤ 2*k-1) (Nat.clog_mono_right k hP)
  have hFactor : 2*NLAToomRootExecution.rootClock k P+48*P+102 ≤ 2*A+96*U+102 := by omega
  have hMul := Nat.mul_le_mul hK hFactor
  change K*(2*NLAToomRootExecution.rootClock k P+48*P+102)+2*NLAToomRootExecution.rootClock k P+
    95*P+52*N+11*(N-d)+23*Uq+3*K+366 ≤
      Nat.clog 2 U*(2*A+96*U+102)+2*A+276*U+3*Nat.clog 2 U+366
  omega

end NLAPolynomialRemainderUniformClock
