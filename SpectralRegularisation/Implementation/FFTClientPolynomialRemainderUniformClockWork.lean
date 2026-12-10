module

/- Attributed source port of PolynomialRemainderUniformClockWork; original pinned source SHA256 b1e80248cf567b7624bf53dfb1effb0babd36c0fb4a04755583cf107b19eebac. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderNodeBoundsWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialRemainderUniformClock
open NLAFFTClientPolynomialRemainderNodeCalls NLAFFTClientPolynomialRemainderNodeBounds

def productClockBound (k U : ℕ) : ℕ :=
  NLAQuotientProductClientBackend.rootClock k (2*U)

def uniformDivisionClock (k U : ℕ) : ℕ :=
  let A := productClockBound k U
  Nat.clog 2 U*(2*A+96*U+102)+2*A+276*U+3*Nat.clog 2 U+366

theorem divisionClock_le_uniform (k N Uq d U : ℕ) (hk : 32 ≤ k)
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
  have hRoot : NLAQuotientProductClientBackend.rootClock k P ≤ A := by
    exact NLAQuotientProductClientBackend.clock_mono P (2*U) hP
  have hFactor : 2*NLAQuotientProductClientBackend.rootClock k P+48*P+102 ≤ 2*A+96*U+102 := by omega
  have hMul := Nat.mul_le_mul hK hFactor
  change K*(2*NLAQuotientProductClientBackend.rootClock k P+48*P+102)+2*NLAQuotientProductClientBackend.rootClock k P+
    95*P+52*N+11*(N-d)+23*Uq+3*K+366 ≤
      Nat.clog 2 U*(2*A+96*U+102)+2*A+276*U+3*Nat.clog 2 U+366
  omega

end NLAFFTClientPolynomialRemainderUniformClock
