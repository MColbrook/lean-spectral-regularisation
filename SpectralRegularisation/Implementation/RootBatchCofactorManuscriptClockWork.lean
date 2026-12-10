module

public import SpectralRegularisation.Implementation.RootBatchCofactorPolynomialClockWork
public import SpectralRegularisation.Implementation.RootBatchJetPairingClockBoundWork
public import SpectralRegularisation.Implementation.RootBatchMomentExponentBalanceWork
public import SpectralRegularisation.Implementation.FFTClientCauchyWholeLogClockWork

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
namespace NLARootBatch.Pairing
open NLAFFTClientCauchyScalarClockBounds NLAFFTClientBatchedCoreArbitraryLogScale
  NLARootBatch.ExactHead NLARootPhaseParameters

def pairedCofactorClock (n r l ptr : ℕ) : ℕ :=
  fastCofactorClock n r l ptr+jetTariff n r l+n*queryTariff r l+
    21*(n*r+r+1)+21*(r*n+n+1)+78

def pairedClockConstant : ℕ :=
  2*scalarQueryConstant+256*NLALocalIterationCauchyMatrixRuntime.rateConstant+14000

theorem paired_cofactor_clock_bound (n r l W ptr : ℕ) (n1 : 1≤n) (rW : r≤W) (lW : l≤W) :
    pairedCofactorClock n r l ptr≤pairedClockConstant*degreeFactor n*(W+1)^5 := by
  have first:=actual_fast_cofactor_clock_bound n r l W ptr n1 rW lW
  have second:=jet_pairing_clock_bound n r l W n1 rW lW
  have power:(W+1)^2≤(W+1)^5:=Nat.pow_le_pow_right (by omega) (by decide)
  have scale: (256*NLALocalIterationCauchyMatrixRuntime.rateConstant+1000)*degreeFactor n*(W+1)^2≤
      (256*NLALocalIterationCauchyMatrixRuntime.rateConstant+1000)*degreeFactor n*(W+1)^5:=by gcongr
  unfold pairedCofactorClock pairedClockConstant
  nlinarith only [first,second,scale]

/-- The actual two-sided cofactor and derivative calls fit the manuscript
phase exponent, including the final rank K+1 and every query address. -/
theorem paired_cofactor_manuscript_clock (n r l ptr : ℕ) (n1 : 1≤n)
    (rK : r≤phaseK n+1) (lK : l≤phaseK n+1) :
    (pairedCofactorClock n r l ptr:ℝ)≤
      23328*(pairedClockConstant:ℝ)*logSix n*(n:ℝ)^(1+545/576:ℝ) := by
  have npos:0<n:=by omega
  have degree:=NLAFFTClientCauchyWholeLogClock.degree_factor_bound n npos
  have shift:(phaseK n:ℝ)+2≤2*((phaseK n:ℝ)+1):=by
    nlinarith only [show (0:ℝ)≤(phaseK n:ℝ) by positivity]
  have logarithm:0≤logSix n:=le_trans (by norm_num) (logSix_ge_one n)
  have factor:(degreeFactor n:ℝ)*((phaseK n:ℝ)+2)^5≤23328*logSix n*(n:ℝ)^(1+545/576:ℝ):=by
    calc
      _ ≤ (3*logSix n*(n:ℝ))*(2*((phaseK n:ℝ)+1))^5:=by gcongr
      _ = 96*logSix n*((n:ℝ)*((phaseK n:ℝ)+1)^5):=by ring
      _ ≤ 96*logSix n*(243*(n:ℝ)^(1+545/576:ℝ)):=
        mul_le_mul_of_nonneg_left (cofactor_phase_power_balance n n1) (by positivity)
      _ = _:=by ring
  have raw:=paired_cofactor_clock_bound n r l (phaseK n+1) ptr n1 rK lK
  have rawReal:(pairedCofactorClock n r l ptr:ℝ)≤
      (pairedClockConstant:ℝ)*(degreeFactor n:ℝ)*((phaseK n:ℝ)+2)^5:=by
    exact_mod_cast raw
  calc
    _ ≤ (pairedClockConstant:ℝ)*((degreeFactor n:ℝ)*((phaseK n:ℝ)+2)^5):=by simpa only [mul_assoc] using rawReal
    _ ≤ (pairedClockConstant:ℝ)*(23328*logSix n*(n:ℝ)^(1+545/576:ℝ)):=
      mul_le_mul_of_nonneg_left factor (by positivity)
    _ = _:=by ring
#print axioms paired_cofactor_clock_bound
#print axioms paired_cofactor_manuscript_clock
end NLARootBatch.Pairing
end
