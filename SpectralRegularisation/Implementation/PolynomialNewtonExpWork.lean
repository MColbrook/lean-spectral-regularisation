module

/- Computed finite polynomial Newton exponential. Every logarithm prefix uses
   the already-derived Newton reciprocal, and every iterate is truncated. -/
public import SpectralRegularisation.Implementation.FormalLogExpCongruenceWork
public import SpectralRegularisation.Implementation.PolynomialLogPrefixWork

@[expose] public section

noncomputable section
namespace NLAPolynomialNewtonExp
open Polynomial NLANewtonReciprocal NLAPolynomialLogPrefix
open NLAFormalLogExp NLAFormalLogExpCongruence NLAFormalNewtonExp
open scoped PowerSeries
variable {K : Type*} [Field K] [CharZero K]

def polynomialExpStep (g f : K[X]) (k : ℕ) : K[X] :=
  truncate (2^(k+1))
    (f*(1+g-logPrefix (2^(k+1)-1) f (inverseApprox f (k+1))))

theorem polynomial_truncation_precision (n : ℕ) (p : K[X]) :
    (PowerSeries.X : K⟦X⟧)^n ∣ (p : K⟦X⟧)-(truncate n p : K⟦X⟧) := by
  apply PowerSeries.X_pow_dvd_iff.mpr
  intro i hi
  simp [map_sub,Polynomial.coeff_coe,truncate_coeff_below n p i hi]

theorem step_logarithm_prefix (f : K[X]) (hf : f.coeff 0=1) (k : ℕ) :
    logPrefix (2^(k+1)-1) f (inverseApprox f (k+1))=
      PowerSeries.trunc (2^(k+1)) (PowerSeries.logOf (f : K⟦X⟧)) := by
  have hn : 0<2^(k+1) := pow_pos (by decide) _
  simpa only [Nat.sub_add_cancel hn] using
    logPrefix_eq_formal (2^(k+1)-1) f (inverseApprox f (k+1)) hf
      (precision_weaken _ _ _ _ (by omega) (inverseApprox_precision f (by simp [hf]) (k+1)))

theorem step_constant (g f : K[X]) (hg : g.coeff 0=0) (hf : f.coeff 0=1) (k : ℕ) :
    (polynomialExpStep g f k).coeff 0=1 := by
  rw [polynomialExpStep,truncate_coeff_below _ _ 0 (pow_pos (by decide) _)]
  simp [coeff_mul,coeff_add,coeff_sub,hg,hf,logPrefix_constant]

theorem step_degree (g f : K[X]) (k : ℕ) :
    (polynomialExpStep g f k).degree<((2^(k+1):ℕ):WithBot ℕ) := truncate_degree _ _

theorem step_matches_formal_precision (g f : K[X]) (hf : f.coeff 0=1) (k : ℕ) :
    (PowerSeries.X : K⟦X⟧)^(2^(k+1)) ∣
      (polynomialExpStep g f k : K⟦X⟧)-newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧) := by
  let n := 2^(k+1)
  let L := logPrefix (n-1) f (inverseApprox f (k+1))
  let p := f*(1+g-L)
  have hL : L=PowerSeries.trunc n (PowerSeries.logOf (f : K⟦X⟧)) := step_logarithm_prefix f hf k
  have hLog := truncation_precision n (PowerSeries.logOf (f : K⟦X⟧))
  rw [←hL] at hLog
  have hFormal : (PowerSeries.X : K⟦X⟧)^n ∣
      (p : K⟦X⟧)-newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧) := by
    convert dvd_mul_of_dvd_right hLog (f : K⟦X⟧) using 1
    dsimp [p,newtonExpStep]
    simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_add,Polynomial.coe_one]
    ring
  have hTrunc : (PowerSeries.X : K⟦X⟧)^n ∣
      (truncate n p : K⟦X⟧)-(p : K⟦X⟧) := by
    simpa only [neg_sub] using dvd_neg.mpr (polynomial_truncation_precision n p)
  convert dvd_add hTrunc hFormal using 1
  change (polynomialExpStep g f k : K⟦X⟧)-_=_
  dsimp [polynomialExpStep,n,p,L]
  ring

theorem step_logarithmic_precision (g f : K[X]) (hg : g.coeff 0=0) (hf : f.coeff 0=1)
    (k : ℕ) (hError : (PowerSeries.X : K⟦X⟧)^(2^k) ∣
      (g : K⟦X⟧)-PowerSeries.logOf (f : K⟦X⟧)) :
    (PowerSeries.X : K⟦X⟧)^(2^(k+1)) ∣
      (g : K⟦X⟧)-PowerSeries.logOf (polynomialExpStep g f k : K⟦X⟧) := by
  have hf' : PowerSeries.constantCoeff (f : K⟦X⟧)=1 := by simpa using hf
  have hg' : PowerSeries.constantCoeff (g : K⟦X⟧)=0 := by simpa using hg
  have hFormal := step_error_doubling (2^k) (g : K⟦X⟧) (f : K⟦X⟧) hg' hf' hError
  have hLog : (PowerSeries.X : K⟦X⟧)^(2^(k+1)) ∣
      PowerSeries.logOf (polynomialExpStep g f k : K⟦X⟧)-
        PowerSeries.logOf (newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧)) :=
    logOf_congruence _ _ _ (by simpa using step_constant g f hg hf k)
      (NLAFormalNewtonExp.step_constant _ _ hg' hf') (step_matches_formal_precision g f hf k)
  have hF : (PowerSeries.X : K⟦X⟧)^(2^(k+1)) ∣
      (g : K⟦X⟧)-PowerSeries.logOf (newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧)) := by
    simpa only [pow_succ,Nat.mul_comm 2] using hFormal
  convert dvd_sub hF hLog using 1
  ring

def polynomialExpApprox (g : K[X]) : ℕ → K[X]
  | 0 => 1
  | k+1 => polynomialExpStep g (polynomialExpApprox g k) k

theorem approximation_constant (g : K[X]) (hg : g.coeff 0=0) (k : ℕ) :
    (polynomialExpApprox g k).coeff 0=1 := by
  induction k with
  | zero => simp [polynomialExpApprox]
  | succ k ih => exact step_constant g _ hg ih k

theorem approximation_degree (g : K[X]) (k : ℕ) :
    (polynomialExpApprox g k).degree<((2^k:ℕ):WithBot ℕ) := by
  cases k with
  | zero => simp [polynomialExpApprox]
  | succ k => exact step_degree g _ k

theorem approximation_logarithmic_precision (g : K[X]) (hg : g.coeff 0=0) (k : ℕ) :
    (PowerSeries.X : K⟦X⟧)^(2^k) ∣ (g : K⟦X⟧)-PowerSeries.logOf (polynomialExpApprox g k : K⟦X⟧) := by
  induction k with
  | zero =>
      have hLog : PowerSeries.logOf (1 : K⟦X⟧)=0 := by simp [PowerSeries.logOf_eq]
      simpa [polynomialExpApprox,hLog] using
        (PowerSeries.X_dvd_iff.mpr (by simpa using hg) : (PowerSeries.X : K⟦X⟧) ∣ (g : K⟦X⟧))
  | succ k ih => exact step_logarithmic_precision g _ hg (approximation_constant g hg k) k ih

theorem approximation_exponential_precision (g : K[X]) (hg : g.coeff 0=0) (k : ℕ) :
    (PowerSeries.X : K⟦X⟧)^(2^k) ∣ expOf (g : K⟦X⟧)-(polynomialExpApprox g k : K⟦X⟧) :=
  exponential_error_of_logarithmic_error _ _ _ (by simpa using hg)
    (by simpa using approximation_constant g hg k) (approximation_logarithmic_precision g hg k)

theorem approximation_eq_exponential_prefix (g : K[X]) (hg : g.coeff 0=0) (k : ℕ) :
    polynomialExpApprox g k=PowerSeries.trunc (2^k) (expOf (g : K⟦X⟧)) := by
  ext i
  rw [PowerSeries.coeff_trunc]
  by_cases hi : i<2^k
  · rw [ite_eq_left hi]
    have h := (PowerSeries.X_pow_dvd_iff.mp (approximation_exponential_precision g hg k)) i hi
    have hh : PowerSeries.coeff i (expOf (g : K⟦X⟧))=(polynomialExpApprox g k).coeff i := by
      simpa only [map_sub,Polynomial.coeff_coe,sub_eq_zero] using h
    exact hh.symm
  · rw [ite_eq_right hi]
    exact (degree_lt_iff_coeff_zero _ _).mp (approximation_degree g k) i (by omega)

end NLAPolynomialNewtonExp
