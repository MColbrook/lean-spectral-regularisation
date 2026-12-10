module

/- Quasilinear bounds for the executed quotient-FFT clients.
   The instruction programs and explicit integer clocks are attributed ports
   of the previously checked polynomial remainder clients.  These new bounds
   retain logarithmic factors instead of replacing them by a positive power
   of the coefficient count. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialRemainderPairTreeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLAFFTClientScalarLogBounds

def logSize (n : ℕ) : ℕ := Nat.clog 2 (n+2)+8
def divisionConstant : ℕ := 32*NLAQuotientProductWrapperRuntime.clockConstant+3000
def pairConstant : ℕ := 2*divisionConstant+159

theorem logSize_ge (n : ℕ) : 8 ≤ logSize n := by
  unfold logSize
  omega

theorem logSize_mono (n m : ℕ) (hnm : n ≤ m) : logSize n ≤ logSize m := by
  have h := Nat.clog_mono_right 2 (Nat.add_le_add_right hnm 2)
  unfold logSize
  omega

theorem clog_relative (P n : ℕ) (hP : P ≤ 8*n) : Nat.clog 2 P+1 ≤ logSize n := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  have hbound : P ≤ 2^(Nat.clog 2 (n+2)+3) := by
    rw [pow_add]
    norm_num
    omega
  have hc := Nat.clog_le_of_le_pow hbound
  unfold logSize
  omega

theorem product_relative (k P n : ℕ) (hn : 0 < n) (hP : P ≤ 8*n) :
    NLAQuotientProductClientBackend.rootClock k P ≤
      8*NLAQuotientProductWrapperRuntime.clockConstant*n*(logSize n)^3 := by
  have hc := clog_relative P n hP
  have hm : max 1 P ≤ 8*n := by omega
  change NLAQuotientProductWrapperRuntime.clockConstant*max 1 P*(Nat.clog 2 P+1)^3 ≤ _
  calc
    _ ≤ NLAQuotientProductWrapperRuntime.clockConstant*(8*n)*(logSize n)^3 := by gcongr
    _ = _ := by ring

theorem division_relative (k U n : ℕ) (hn : 0 < n) (hU : U ≤ 4*n) :
    NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k U ≤
      divisionConstant*n*(logSize n)^4 := by
  let L := logSize n
  let C := NLAQuotientProductWrapperRuntime.clockConstant
  let V := n*L^3
  let A := NLAFFTClientPolynomialRemainderUniformClock.productClockBound k U
  have hL : 1 ≤ L := (by decide : 1 ≤ 8).trans (logSize_ge n)
  have hcube : 1 ≤ L^3 := by simpa only [one_pow] using Nat.pow_le_pow_left hL 3
  have hnV : n ≤ V := by dsimp only [V]; nlinarith only [hcube]
  have hV : 1 ≤ V := by omega
  have hclog : Nat.clog 2 U ≤ L := by
    have h := clog_relative U n (by omega)
    omega
  have hA : A ≤ 8*C*V := by
    have h := product_relative k (2*U) n hn (by omega)
    simpa only [A,NLAFFTClientPolynomialRemainderUniformClock.productClockBound,C,V,L,
      Nat.mul_assoc] using h
  have hInside : 2*A+96*U+102 ≤ (16*C+486)*V := by
    nlinarith only [hA,hU,hnV,hV]
  have hTail : 2*A+276*U+366 ≤ (16*C+1470)*V := by
    nlinarith only [hA,hU,hnV,hV]
  have hInsideL := Nat.mul_le_mul hclog hInside
  have hTailL : (16*C+1470)*V ≤ L*((16*C+1470)*V) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((16*C+1470)*V) hL
  have hExtra : 3*Nat.clog 2 U ≤ 3*L*V := by
    nlinarith only [hclog,hV]
  have hTotal : NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k U ≤
      (32*C+1959)*V*L := by
    have heq : NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k U =
        Nat.clog 2 U*(2*A+96*U+102)+(2*A+276*U+366)+3*Nat.clog 2 U := by
      dsimp only [NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock,A]
      ring
    rw [heq]
    nlinarith only [hInsideL,hTail,hTailL,hExtra]
  calc
    _ ≤ (32*C+1959)*V*L := hTotal
    _ ≤ (32*C+3000)*V*L := by gcongr <;> omega
    _ = divisionConstant*n*(logSize n)^4 := by
      dsimp only [V,L,C,divisionConstant]
      ring

theorem pair_relative (k R n : ℕ) (hn : 0 < n) (hR : R ≤ n) :
    NLAFFTClientPolynomialRemainderPairTree.pairClock k R ≤
      pairConstant*n*(logSize n)^4 := by
  have hd := division_relative k (2*R+1) n hn (by omega)
  have hL : 1 ≤ (logSize n)^4 := by
    simpa only [one_pow] using Nat.pow_le_pow_left ((by decide : 1 ≤ 8).trans (logSize_ge n)) 4
  have hnL : n ≤ n*(logSize n)^4 := by nlinarith only [hL]
  have hone : 1 ≤ n*(logSize n)^4 := by omega
  change 2*NLAFFTClientPolynomialRemainderUniformClock.uniformDivisionClock k (2*R+1)+38*R+121 ≤ _
  unfold pairConstant
  nlinarith only [hd,hR,hnL,hone]

theorem logSize_scale_two (R n : ℕ) (hR : R ≤ 2*n) : logSize R ≤ 2*logSize n := by
  have hn := Nat.le_pow_clog (by decide : 1 < 2) (n+2)
  have hbound : R+2 ≤ 2^(Nat.clog 2 (n+2)+1) := by rw [pow_succ]; omega
  have hc := Nat.clog_le_of_le_pow hbound
  unfold logSize
  omega

theorem product_weighted (k A R P n : ℕ) (hR : 0 < R) (hmass : A*R ≤ n)
    (hRsize : R ≤ n) (hP : P ≤ 8*R) :
    A*NLAQuotientProductClientBackend.rootClock k P ≤
      8*NLAQuotientProductWrapperRuntime.clockConstant*n*(logSize n)^3 := by
  have hroot := product_relative k P R hR hP
  have hlog := logSize_mono R n hRsize
  calc
    _ ≤ A*(8*NLAQuotientProductWrapperRuntime.clockConstant*R*(logSize R)^3) :=
      Nat.mul_le_mul_left A hroot
    _ = 8*NLAQuotientProductWrapperRuntime.clockConstant*(A*R)*(logSize R)^3 := by ring
    _ ≤ _ := by gcongr

theorem pair_weighted (k A R n : ℕ) (hR : 0 < R) (hmass : A*R ≤ n) (hRsize : R ≤ n) :
    A*NLAFFTClientPolynomialRemainderPairTree.pairClock k R ≤
      pairConstant*n*(logSize n)^4 := by
  have hpair := pair_relative k R R hR (by omega)
  have hlog := logSize_mono R n hRsize
  calc
    _ ≤ A*(pairConstant*R*(logSize R)^4) := Nat.mul_le_mul_left A hpair
    _ = pairConstant*(A*R)*(logSize R)^4 := by ring
    _ ≤ _ := by gcongr

end NLAFFTClientScalarLogBounds
