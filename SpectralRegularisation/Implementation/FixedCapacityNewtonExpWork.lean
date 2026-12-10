module

/- A fixed-capacity Newton exponential uses the same padded count at every
   round. Its extra logarithmic work is charged in the forthcoming RAM loop. -/
public import SpectralRegularisation.Implementation.PolynomialNewtonExpWork

@[expose] public section

noncomputable section
namespace NLAFixedCapacityNewtonExp
open Polynomial NLANewtonReciprocal NLAPolynomialLogPrefix NLAPolynomialNewtonExp
open NLAFormalLogExp NLAFormalLogExpCongruence NLAFormalNewtonExp
open scoped PowerSeries
variable {K : Type*} [Field K] [CharZero K]

def fixedStep (g f : K[X]) (capacityDepth : ℕ) : K[X] :=
  truncate (2^capacityDepth)
    (f*(1+g-logPrefix (2^capacityDepth-1) f (inverseApprox f capacityDepth)))

theorem fixed_log_prefix (f : K[X]) (hf : f.coeff 0=1) (d : ℕ) :
    logPrefix (2^d-1) f (inverseApprox f d)=
      PowerSeries.trunc (2^d) (PowerSeries.logOf (f : K⟦X⟧)) := by
  have hn : 0<2^d := pow_pos (by decide) _
  simpa only [Nat.sub_add_cancel hn] using
    logPrefix_eq_formal (2^d-1) f (inverseApprox f d) hf
      (precision_weaken _ _ _ _ (by omega) (inverseApprox_precision f (by simp [hf]) d))

theorem fixedStep_constant (g f : K[X]) (hg : g.coeff 0=0) (hf : f.coeff 0=1) (d : ℕ) :
    (fixedStep g f d).coeff 0=1 := by
  rw [fixedStep,truncate_coeff_below _ _ 0 (pow_pos (by decide) _)]
  simp [coeff_mul,coeff_add,coeff_sub,hg,hf,logPrefix_constant]

theorem fixedStep_degree (g f : K[X]) (d : ℕ) :
    (fixedStep g f d).degree<((2^d:ℕ):WithBot ℕ) := truncate_degree _ _

theorem fixedStep_matches_formal (g f : K[X]) (hf : f.coeff 0=1) (d : ℕ) :
    (PowerSeries.X : K⟦X⟧)^(2^d) ∣
      (fixedStep g f d : K⟦X⟧)-newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧) := by
  let L := logPrefix (2^d-1) f (inverseApprox f d)
  let p := f*(1+g-L)
  have hL : L=PowerSeries.trunc (2^d) (PowerSeries.logOf (f : K⟦X⟧)) := fixed_log_prefix f hf d
  have hLog := truncation_precision (2^d) (PowerSeries.logOf (f : K⟦X⟧))
  rw [←hL] at hLog
  have hFormal : (PowerSeries.X : K⟦X⟧)^(2^d) ∣
      (p : K⟦X⟧)-newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧) := by
    convert dvd_mul_of_dvd_right hLog (f : K⟦X⟧) using 1
    dsimp [p,newtonExpStep]
    simp only [Polynomial.coe_mul,Polynomial.coe_sub,Polynomial.coe_add,Polynomial.coe_one]
    ring
  have hTrunc : (PowerSeries.X : K⟦X⟧)^(2^d) ∣
      (truncate (2^d) p : K⟦X⟧)-(p : K⟦X⟧) := by
    simpa only [neg_sub] using dvd_neg.mpr (polynomial_truncation_precision (2^d) p)
  convert dvd_add hTrunc hFormal using 1
  dsimp [fixedStep,p,L]
  ring

theorem series_precision_weaken (n m : ℕ) (s : K⟦X⟧) (hnm : n≤m)
    (h : (PowerSeries.X : K⟦X⟧)^m ∣ s) : (PowerSeries.X : K⟦X⟧)^n ∣ s := by
  have hPower : (PowerSeries.X : K⟦X⟧)^n ∣ PowerSeries.X^m :=
    ⟨PowerSeries.X^(m-n),by rw [←pow_add,Nat.add_sub_of_le hnm]⟩
  exact dvd_trans hPower h

theorem fixedStep_precision (g f : K[X]) (hg : g.coeff 0=0) (hf : f.coeff 0=1)
    (d j : ℕ) (hj : j<d) (hError : (PowerSeries.X : K⟦X⟧)^(2^j) ∣
      (g : K⟦X⟧)-PowerSeries.logOf (f : K⟦X⟧)) :
    (PowerSeries.X : K⟦X⟧)^(2^(j+1)) ∣ (g : K⟦X⟧)-PowerSeries.logOf (fixedStep g f d : K⟦X⟧) := by
  have hf' : PowerSeries.constantCoeff (f : K⟦X⟧)=1 := by simpa using hf
  have hg' : PowerSeries.constantCoeff (g : K⟦X⟧)=0 := by simpa using hg
  have hMatch := series_precision_weaken (2^(j+1)) (2^d) _
    (Nat.pow_le_pow_right (by decide) (by omega)) (fixedStep_matches_formal g f hf d)
  have hLog := logOf_congruence (2^(j+1)) _ _
    (by simpa using fixedStep_constant g f hg hf d) (NLAFormalNewtonExp.step_constant _ _ hg' hf') hMatch
  have hFormal : (PowerSeries.X : K⟦X⟧)^(2^(j+1)) ∣
      (g : K⟦X⟧)-PowerSeries.logOf (newtonExpStep (g : K⟦X⟧) (f : K⟦X⟧)) := by
    simpa only [pow_succ,Nat.mul_comm 2] using step_error_doubling (2^j) _ _ hg' hf' hError
  convert dvd_sub hFormal hLog using 1
  ring

def fixedApprox (g : K[X]) (capacityDepth : ℕ) : ℕ → K[X]
  | 0 => 1
  | j+1 => fixedStep g (fixedApprox g capacityDepth j) capacityDepth

theorem fixedApprox_constant (g : K[X]) (hg : g.coeff 0=0) (d j : ℕ) :
    (fixedApprox g d j).coeff 0=1 := by
  induction j with
  | zero => simp [fixedApprox]
  | succ j ih => exact fixedStep_constant g _ hg ih d

theorem fixedApprox_degree (g : K[X]) (d j : ℕ) :
    (fixedApprox g d j).degree<((2^d:ℕ):WithBot ℕ) := by
  cases j with
  | zero =>
      exact lt_of_le_of_lt (by simp [fixedApprox] : (fixedApprox g d 0).degree≤0)
        (by exact_mod_cast (pow_pos (by decide : 0<(2:ℕ)) d))
  | succ j => exact fixedStep_degree g _ d

theorem fixedApprox_logarithmic_precision (g : K[X]) (hg : g.coeff 0=0) (d j : ℕ) (hj : j≤d) :
    (PowerSeries.X : K⟦X⟧)^(2^j) ∣ (g : K⟦X⟧)-PowerSeries.logOf (fixedApprox g d j : K⟦X⟧) := by
  induction j with
  | zero =>
      have hLog : PowerSeries.logOf (1 : K⟦X⟧)=0 := by simp [PowerSeries.logOf_eq]
      simpa [fixedApprox,hLog] using
        (PowerSeries.X_dvd_iff.mpr (by simpa using hg) : (PowerSeries.X : K⟦X⟧) ∣ (g : K⟦X⟧))
  | succ j ih => exact fixedStep_precision g _ hg (fixedApprox_constant g hg d j) d j (by omega) (ih (by omega))

theorem fixedApprox_exponential_precision (g : K[X]) (hg : g.coeff 0=0) (d : ℕ) :
    (PowerSeries.X : K⟦X⟧)^(2^d) ∣ expOf (g : K⟦X⟧)-(fixedApprox g d d : K⟦X⟧) :=
  exponential_error_of_logarithmic_error _ _ _ (by simpa using hg)
    (by simpa using fixedApprox_constant g hg d d) (fixedApprox_logarithmic_precision g hg d d le_rfl)

theorem fixedApprox_eq_exponential_prefix (g : K[X]) (hg : g.coeff 0=0) (d : ℕ) :
    fixedApprox g d d=PowerSeries.trunc (2^d) (expOf (g : K⟦X⟧)) := by
  ext i
  rw [PowerSeries.coeff_trunc]
  by_cases hi : i<2^d
  · rw [ite_eq_left hi]
    have h := (PowerSeries.X_pow_dvd_iff.mp (fixedApprox_exponential_precision g hg d)) i hi
    have hh : PowerSeries.coeff i (expOf (g : K⟦X⟧))=(fixedApprox g d d).coeff i := by
      simpa only [map_sub,Polynomial.coeff_coe,sub_eq_zero] using h
    exact hh.symm
  · rw [ite_eq_right hi]
    exact (degree_lt_iff_coeff_zero _ _).mp (fixedApprox_degree g d d) i (by omega)

end NLAFixedCapacityNewtonExp
