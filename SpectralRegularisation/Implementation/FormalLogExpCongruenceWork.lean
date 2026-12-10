module

/- Formal log/exp respect finite coefficient precision. These exact identities
   justify truncating the future Newton program's arrays. -/
public import Mathlib.Algebra.Algebra.Rat
public import SpectralRegularisation.Implementation.FormalNewtonExpWork
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

noncomputable section
namespace NLAFormalLogExpCongruence
open PowerSeries NLAFormalLogExp NLAFormalLogExpPrecision
variable {K : Type*} [Field K] [CharZero K]

theorem logOf_congruence (n : ℕ) (f g : K⟦X⟧)
    (hf : constantCoeff f=1) (hg : constantCoeff g=1)
    (hPrecision : (X : K⟦X⟧)^n ∣ f-g) : (X : K⟦X⟧)^n ∣ logOf f-logOf g := by
  let delta := (f-g)*g⁻¹
  have hDelta : constantCoeff delta=0 := by simp [delta,hf,hg]
  have hCancel : g*g⁻¹=1 := PowerSeries.mul_inv_cancel g (by simp [hg])
  have hRecover : f=(1+delta)*g := by
    dsimp [delta]
    calc
      f = g+(f-g)*(g*g⁻¹) := by rw [hCancel];ring
      _ = (1+(f-g)*g⁻¹)*g := by ring
  have hLog : logOf f-logOf g=logOf (1+delta) := by
    rw [hRecover,logOf_product _ g (by simp [hDelta]) hg]
    ring
  rw [hLog]
  exact logOf_precision n delta hDelta (dvd_mul_of_dvd_left hPrecision g⁻¹)

theorem expOf_congruence (n : ℕ) (g h : K⟦X⟧)
    (hg : constantCoeff g=0) (hh : constantCoeff h=0)
    (hPrecision : (X : K⟦X⟧)^n ∣ g-h) : (X : K⟦X⟧)^n ∣ expOf g-expOf h := by
  have hDelta : constantCoeff (g-h)=0 := by simp [hg,hh]
  have hExpand : expOf g=expOf h*expOf (g-h) := by
    have hAdd : g=h+(g-h) := by ring
    conv_lhs => rw [hAdd,expOf_add h _ hh hDelta]
  rw [hExpand,show expOf h*expOf (g-h)-expOf h=expOf h*(expOf (g-h)-1) by ring]
  exact dvd_mul_of_dvd_right (expOf_precision n _ hDelta hPrecision) (expOf h)

theorem truncation_precision (n : ℕ) (f : K⟦X⟧) :
    (X : K⟦X⟧)^n ∣ f-(PowerSeries.trunc n f : K⟦X⟧) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  simp [map_sub,Polynomial.coeff_coe,PowerSeries.coeff_trunc,hi]

theorem truncation_constant (n : ℕ) (hn : 0<n) (f : K⟦X⟧) :
    constantCoeff (PowerSeries.trunc n f : K⟦X⟧)=constantCoeff f := by
  simpa [Polynomial.coeff_coe,PowerSeries.coeff_trunc,hn] using
    (Polynomial.coeff_coe (PowerSeries.trunc n f) 0)

theorem trunc_eq_of_precision (n : ℕ) (f g : K⟦X⟧)
    (hPrecision : (X : K⟦X⟧)^n ∣ f-g) : PowerSeries.trunc n f=PowerSeries.trunc n g := by
  ext i
  rw [PowerSeries.coeff_trunc,PowerSeries.coeff_trunc]
  by_cases hi : i<n
  · rw [ite_eq_left hi,ite_eq_left hi]
    have h := (X_pow_dvd_iff.mp hPrecision) i hi
    simpa only [map_sub,sub_eq_zero] using h
  · rw [ite_eq_right hi,ite_eq_right hi]

end NLAFormalLogExpCongruence
