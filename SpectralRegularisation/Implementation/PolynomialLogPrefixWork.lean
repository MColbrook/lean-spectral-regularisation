module

/- The finite logarithm is computed by derivative, an already-computed Newton
   reciprocal, ordinary product and finite integration. The reciprocal precision
   below is discharged by the existing inverseApprox theorem, not a log oracle. -/
public import Mathlib.Algebra.Algebra.Rat
public import SpectralRegularisation.Implementation.FormalLogExpWork
public import SpectralRegularisation.Implementation.PolynomialPrefixIntegralWork
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace NLAPolynomialLogPrefix
open Polynomial NLANewtonReciprocal NLAPolynomialPrefixIntegral
open scoped PowerSeries
variable {K : Type*} [Field K] [CharZero K]

def logPrefix (n : ℕ) (f reciprocal : K[X]) : K[X] :=
  integratePrefix n (truncate n (f.derivative*reciprocal))

theorem logPrefix_degree (n : ℕ) (f reciprocal : K[X]) :
    (logPrefix n f reciprocal).degree<((n+1:ℕ):WithBot ℕ) :=
  integratePrefix_degree n _

theorem logPrefix_constant (n : ℕ) (f reciprocal : K[X]) :
    (logPrefix n f reciprocal).coeff 0=0 := coeff_zero n _

theorem logPrefix_derivative (n : ℕ) (f reciprocal : K[X]) :
    (logPrefix n f reciprocal).derivative=truncate n (f.derivative*reciprocal) := by
  rw [logPrefix,derivative_integratePrefix,truncate_idempotent]

theorem integrate_series_derivative (n : ℕ) (s : K⟦X⟧) :
    integratePrefix n (PowerSeries.trunc n (PowerSeries.derivative s))=
      PowerSeries.trunc (n+1) s-C (PowerSeries.constantCoeff s) := by
  ext i
  cases i with
  | zero => simp [NLAPolynomialPrefixIntegral.coeff_zero,coeff_sub,PowerSeries.coeff_trunc]
  | succ i =>
      rw [coeff_succ,coeff_sub,PowerSeries.coeff_trunc,PowerSeries.coeff_trunc,coeff_C,
        ite_eq_right (by omega : i+1≠0),sub_zero]
      by_cases hi : i<n
      · rw [ite_eq_left hi,ite_eq_left (by omega : i+1<n+1),ite_eq_left hi,
          PowerSeries.coeff_derivative]
        have hNe : ((i+1:ℕ):K)≠0 := by exact_mod_cast Nat.succ_ne_zero i
        simpa only [Nat.cast_add,Nat.cast_one] using mul_div_cancel_right₀ (PowerSeries.coeff (i+1) s) hNe
      · rw [ite_eq_right hi,ite_eq_right (by omega : ¬i+1<n+1)]

theorem derivative_log_prefix_of_reciprocal (n : ℕ) (f reciprocal : K[X])
    (hf : f.coeff 0=1) (hRec : ReciprocalPrecision n f reciprocal) :
    truncate n (f.derivative*reciprocal)=
      PowerSeries.trunc n (PowerSeries.derivative (PowerSeries.logOf (f : K⟦X⟧))) := by
  let s : K⟦X⟧ := f
  let r : K⟦X⟧ := reciprocal
  let d := PowerSeries.derivative (PowerSeries.logOf s)
  have hConstant : PowerSeries.constantCoeff s=1 := by simpa [s] using hf
  have hDerivative : d*s=(f.derivative : K⟦X⟧) := by
    simpa [d,s,PowerSeries.derivative_coe] using NLAFormalLogExp.derivative_logOf_mul s hConstant
  have hSeries : (PowerSeries.X : K⟦X⟧)^n ∣ 1-s*r := by
    obtain ⟨a,ha⟩ := hRec
    refine ⟨(a : K⟦X⟧),?_⟩
    have h := congrArg (fun p : K[X] => (p : K⟦X⟧)) ha
    simpa [s,r] using h
  have hNeg : (PowerSeries.X : K⟦X⟧)^n ∣ s*r-1 := by
    simpa only [neg_sub] using dvd_neg.mpr hSeries
  have hDifference : (PowerSeries.X : K⟦X⟧)^n ∣ (f.derivative : K⟦X⟧)*r-d := by
    convert dvd_mul_of_dvd_right hNeg d using 1
    rw [←hDerivative]
    ring
  ext i
  rw [truncate_coeff,PowerSeries.coeff_trunc]
  by_cases hi : i<n
  · rw [ite_eq_left hi,ite_eq_left hi]
    have h := (PowerSeries.X_pow_dvd_iff.mp hDifference) i hi
    have hh : PowerSeries.coeff i ((f.derivative : K⟦X⟧)*(reciprocal : K⟦X⟧))=
        PowerSeries.coeff i (PowerSeries.derivative (PowerSeries.logOf (f : K⟦X⟧))) := by
      simpa only [r,d,s,map_sub,sub_eq_zero] using h
    rw [← Polynomial.coe_mul,Polynomial.coeff_coe] at hh
    exact hh
  · rw [ite_eq_right hi,ite_eq_right hi]

theorem logPrefix_eq_formal (n : ℕ) (f reciprocal : K[X])
    (hf : f.coeff 0=1) (hRec : ReciprocalPrecision n f reciprocal) :
    logPrefix n f reciprocal=PowerSeries.trunc (n+1) (PowerSeries.logOf (f : K⟦X⟧)) := by
  rw [logPrefix,derivative_log_prefix_of_reciprocal n f reciprocal hf hRec,
    integrate_series_derivative,PowerSeries.constantCoeff_logOf (by simpa using hf),map_zero,sub_zero]

theorem logPrefix_inverseApprox (f : K[X]) (hf : f.coeff 0=1) (k : ℕ) :
    logPrefix (2^k) f (inverseApprox f k)=
      PowerSeries.trunc (2^k+1) (PowerSeries.logOf (f : K⟦X⟧)) :=
  logPrefix_eq_formal _ _ _ hf (inverseApprox_precision f (by simp [hf]) k)

end NLAPolynomialLogPrefix
