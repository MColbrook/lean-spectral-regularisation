module

public import SpectralRegularisation.Implementation.RootIndividualPolynomialLogWork
public import SpectralRegularisation.Implementation.RootTerminalRawInputPolynomialWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference
open NLARootTerminalClock

/-- Preserve the polynomial dimension dependence in the terminal worker's
verified raw precision/address calculation, before applying the logarithm. -/
theorem retained_root_scale_polynomial (n F : ℕ) :
    rootScale n (F*(n+1)^2)≤(2^80+F+300)*(n+1)^10 := by
  have one : 1≤(n+1)^10:=one_le_pow₀ (by omega)
  have linear : n+1≤(n+1)^10:=by
    calc
      n+1=(n+1)^1:=by rw [pow_one]
      _≤(n+1)^10:=pow_le_pow_right₀ (by omega) (by decide)
  have ns : n≤(n+1)^10:=by omega
  have square : (n+1)^2≤(n+1)^10:=pow_le_pow_right₀ (by omega) (by decide)
  have nsquare : n^2≤(n+1)^10:=by
    apply le_trans _ square
    gcongr
    omega
  have big : 128*n*n*(512*n)^8≤(128*512^8)*(n+1)^10:=by
    calc
      _=(128*512^8)*n^10:=by ring
      _≤_:=Nat.mul_le_mul_left _ (by gcongr;omega)
  have small:=Nat.mul_le_mul_left 128 nsquare
  have frontier:=Nat.mul_le_mul_left F square
  have overhead:=Nat.mul_le_mul_left 146 linear
  have constant:=Nat.mul_le_mul_left 4 one
  unfold rootScale
  nlinarith only [big,small,frontier,overhead,constant,ns]

theorem retained_root_input_polynomial {n L front : ℕ} (F : ℕ) (hL : 1≤L)
    (cap : front≤F*(n+1)^2*L^8) :
    n+2*NLALocalIterationRootPrecisionProgram.requestedBits n L+
      NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))+3≤
        (2^80+F+300)*(n+1)^10*L^8 := by
  exact (raw_input_polynomial (F*(n+1)^2) hL cap).trans
    (Nat.mul_le_mul_right (L^8) (retained_root_scale_polynomial n F))

theorem retained_root_input_log {n L front : ℕ} (F : ℕ) (hL : 1≤L)
    (cap : front≤F*(n+1)^2*L^8) :
    (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
      (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)≤
      (Nat.clog 2 (2^80+F+300)+19:ℕ)+
        ((10:ℝ)/Real.log 2)*Real.log (n+1:ℕ)+((8:ℝ)/Real.log 2)*Real.log (L:ℝ) := by
  simpa [NLARootRecursionLogSize.inputLog,Nat.add_assoc] using
    polynomial_input_log (2^80+F+300) 10 8 (by omega) hL (retained_root_input_polynomial F hL cap)

end NLARootIndividualReference
end
