module

/- Exact Newton-exponential error doubling. This is formal-series algebra;
   the future truncated ordinary-array implementation is not asserted here. -/
public import SpectralRegularisation.Implementation.FormalLogExpPrecisionWork

@[expose] public section

noncomputable section
namespace NLAFormalNewtonExp
open PowerSeries NLAFormalLogExp NLAFormalLogExpPrecision
variable {K : Type*} [CommRing K] [Algebra ℚ K]

def newtonExpStep (g f : K⟦X⟧) : K⟦X⟧ := f*(1+g-logOf f)

theorem step_constant (g f : K⟦X⟧) (hg : constantCoeff g=0) (hf : constantCoeff f=1) :
    constantCoeff (newtonExpStep g f)=1 := by
  simp [newtonExpStep,hg,hf,constantCoeff_logOf hf]

theorem step_logarithmic_error (g f : K⟦X⟧)
    (hg : constantCoeff g=0) (hf : constantCoeff f=1) :
    g-logOf (newtonExpStep g f)=
      (g-logOf f)-logOf (1+(g-logOf f)) := by
  have hDelta : constantCoeff (g-logOf f)=0 := by simp [hg,constantCoeff_logOf hf]
  have hOne : constantCoeff (1+(g-logOf f))=1 := by simp [hDelta]
  have hStep : newtonExpStep g f=f*(1+(g-logOf f)) := by dsimp [newtonExpStep]; ring
  rw [hStep,logOf_product f _ hf hOne]
  ring

theorem step_error_doubling (n : ℕ) (g f : K⟦X⟧)
    (hg : constantCoeff g=0) (hf : constantCoeff f=1)
    (hError : (X : K⟦X⟧)^n ∣ g-logOf f) :
    (X : K⟦X⟧)^(2*n) ∣ g-logOf (newtonExpStep g f) := by
  rw [step_logarithmic_error g f hg hf]
  exact logOf_newton_error_precision n _ (by simp [hg,constantCoeff_logOf hf]) hError

theorem exponential_error_of_logarithmic_error (n : ℕ) (g f : K⟦X⟧)
    (hg : constantCoeff g=0) (hf : constantCoeff f=1)
    (hError : (X : K⟦X⟧)^n ∣ g-logOf f) : (X : K⟦X⟧)^n ∣ expOf g-f := by
  let delta := g-logOf f
  have hDelta : constantCoeff delta=0 := by simp [delta,hg,constantCoeff_logOf hf]
  have hExpand : expOf g=f*expOf delta := by
    have hAdd : g=logOf f+delta := by dsimp [delta];ring
    rw [hAdd,expOf_add _ _ (constantCoeff_logOf hf) hDelta,expOf_logOf f hf]
  rw [hExpand,show f*expOf delta-f=f*(expOf delta-1) by ring]
  exact dvd_mul_of_dvd_right (expOf_precision n delta hDelta hError) f

def expNewton (g : K⟦X⟧) : ℕ → K⟦X⟧
  | 0 => 1
  | k+1 => newtonExpStep g (expNewton g k)

theorem expNewton_constant (g : K⟦X⟧) (hg : constantCoeff g=0) (k : ℕ) :
    constantCoeff (expNewton g k)=1 := by
  induction k with
  | zero => simp [expNewton]
  | succ k ih => exact step_constant g _ hg ih

theorem expNewton_logarithmic_precision (g : K⟦X⟧) (hg : constantCoeff g=0) (k : ℕ) :
    (X : K⟦X⟧)^(2^k) ∣ g-logOf (expNewton g k) := by
  induction k with
  | zero =>
      have hLog : logOf (1 : K⟦X⟧)=0 := by simp [logOf_eq]
      simpa [expNewton,hLog] using (X_dvd_iff.mpr hg : (X : K⟦X⟧) ∣ g)
  | succ k ih =>
      simpa only [expNewton,pow_succ,Nat.mul_comm 2] using
        step_error_doubling (2^k) g (expNewton g k) hg (expNewton_constant g hg k) ih

theorem expNewton_exponential_precision (g : K⟦X⟧) (hg : constantCoeff g=0) (k : ℕ) :
    (X : K⟦X⟧)^(2^k) ∣ expOf g-expNewton g k :=
  exponential_error_of_logarithmic_error _ g _ hg (expNewton_constant g hg k)
    (expNewton_logarithmic_precision g hg k)

end NLAFormalNewtonExp
