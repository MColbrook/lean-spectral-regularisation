module

public import SpectralRegularisation.Implementation.PolynomialFullGcdOuterClockBudgetWork
public import SpectralRegularisation.Implementation.PolynomialFullGcdRoundCountWork

@[expose] public section

/-! Positive-epsilon uniform outer-cost absorption. These numerical bounds
consume the derived ghost round count; they do not assume a machine trace. -/
noncomputable section
namespace NLAPolynomialFullGcdOuterRate
open NLAPolynomialHalfGcdProductGrowth NLAPolynomialFullGcdHalfRoundRate
open NLAPolynomialFullGcdOuterClockBudget NLAPolynomialFullGcdRoundCount

def clockConstant (power : ℕ) : ℝ := 2*halfRoundRateConstant power+
  2*NLAPolynomialFullGcdNonbaseRate.rateConstant power+1000

def monicClockConstant (power : ℕ) : ℝ := clockConstant power+1000

theorem clockConstant_positive (power : ℕ) : 0 < clockConstant power := by
  have h:=halfRoundRateConstant_positive power
  have c:=NLAPolynomialFullGcdNonbaseRate.rateConstant_positive power
  unfold clockConstant
  linarith

theorem roundBudget_bound (power size : ℕ) (hs : 0 < size) :
    roundBudget power size ≤ clockConstant power*((Nat.clog 2 (2*size+1):ℝ)+1)^2*
      ((2*size:ℕ):ℝ)^exponent power := by
  let L:ℝ:=(Nat.clog 2 (2*size+1):ℝ)+1
  let V:ℝ:=((2*size:ℕ):ℝ)^exponent power
  have hA:=le_of_lt (halfRoundRateConstant_positive power)
  have hC:=le_of_lt (NLAPolynomialFullGcdNonbaseRate.rateConstant_positive power)
  have hp : 0 ≤ exponent power := by unfold exponent;positivity
  have hl : 1 ≤ L := by
    dsimp [L]
    have h : 0 ≤ (Nat.clog 2 (2*size+1):ℝ) := by positivity
    linarith only [h]
  have hb : (1:ℝ) ≤ ((2*size:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*size)
  have hv : 1 ≤ V := by
    dsimp [V]
    calc
      (1:ℝ)=(1:ℝ)^exponent power := by simp
      _ ≤ ((2*size:ℕ):ℝ)^exponent power := by gcongr
  have hl2 : 1 ≤ L^2 := by nlinarith only [hl]
  have hprod : 1 ≤ L^2*V := by
    calc
      (1:ℝ) ≤ V := hv
      _=1*V := by ring
      _≤L^2*V := mul_le_mul_of_nonneg_right hl2 (by linarith only [hv])
  have hlog:=Nat.clog_mono_right 2 (by omega : size+1 ≤ 2*size+1)
  have hsLe : (size:ℝ) ≤ ((2*size:ℕ):ℝ) := by exact_mod_cast (by omega : size ≤ 2*size)
  have hn : nonbaseBudget power size ≤ NLAPolynomialFullGcdNonbaseRate.rateConstant power*L^2*V := by
    dsimp [nonbaseBudget,L,V]
    gcongr
  have hvSmall : (size:ℝ)^exponent power ≤ V := by dsimp [V];gcongr
  have hj : joinBudget power size ≤ NLAPolynomialFullGcdNonbaseRate.rateConstant power*L^2*V := by
    calc
      joinBudget power size=NLAPolynomialFullGcdNonbaseRate.rateConstant power*1*(size:ℝ)^exponent power := by simp [joinBudget]
      _≤NLAPolynomialFullGcdNonbaseRate.rateConstant power*L^2*V := by gcongr
  change 2*(halfRoundRateConstant power*L^2*V)+nonbaseBudget power size+joinBudget power size+100 ≤
    (2*halfRoundRateConstant power+2*NLAPolynomialFullGcdNonbaseRate.rateConstant power+1000)*L^2*V
  nlinarith only [hn,hj,hprod]

theorem rounds_budget_bound (power size : ℕ) (f g : Polynomial ℂ) (hf : f≠0)
    (ho : g.natDegree ≤ f.natDegree) (hs : f.natDegree+1 ≤ size) :
    (outerRounds f g hf ho:ℝ)*roundBudget power size ≤
      clockConstant power*((Nat.clog 2 (2*size+1):ℝ)+1)^3*((2*size:ℕ):ℝ)^exponent power := by
  have hsPos : 0 < size := by omega
  have count:=outerRounds_le_clog f g hf ho
  have logBound:=Nat.clog_mono_right 2 (by omega : f.natDegree+1 ≤ 2*size+1)
  have countReal : (outerRounds f g hf ho:ℝ) ≤ (Nat.clog 2 (2*size+1):ℝ)+1 := by exact_mod_cast (by omega : outerRounds f g hf ho ≤ Nat.clog 2 (2*size+1)+1)
  calc
    (outerRounds f g hf ho:ℝ)*roundBudget power size ≤
        ((Nat.clog 2 (2*size+1):ℝ)+1)*roundBudget power size :=
      mul_le_mul_of_nonneg_right countReal (le_of_lt (roundBudget_positive power size))
    _≤((Nat.clog 2 (2*size+1):ℝ)+1)*(clockConstant power*((Nat.clog 2 (2*size+1):ℝ)+1)^2*((2*size:ℕ):ℝ)^exponent power) :=
      mul_le_mul_of_nonneg_left (roundBudget_bound power size hsPos) (by positivity)
    _=clockConstant power*((Nat.clog 2 (2*size+1):ℝ)+1)^3*((2*size:ℕ):ℝ)^exponent power := by ring

end NLAPolynomialFullGcdOuterRate
end
