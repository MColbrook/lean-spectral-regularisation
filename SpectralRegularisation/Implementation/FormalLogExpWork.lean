module

/- Formal identities supporting the forthcoming executable truncated log/exp
   routines. Mathlib's formal exp/log results are by Yuma Mizuno and Ralf
   Stephan. These series are specifications, never machine instructions. -/
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
namespace NLAFormalLogExp
open PowerSeries
variable {K : Type*} [CommRing K] [Algebra ℚ K]

def expOf (g : K⟦X⟧) : K⟦X⟧ := (PowerSeries.exp K).subst g

omit [Algebra ℚ K] in
theorem hasSubst_of_constant_zero (g : K⟦X⟧) (hg : constantCoeff g=0) :
    HasSubst g := HasSubst.of_constantCoeff_zero' hg

omit [Algebra ℚ K] in
theorem hasSubst_sub_one (f : K⟦X⟧) (hf : constantCoeff f=1) :
    HasSubst (f-1) :=
  HasSubst.of_constantCoeff_zero' (by simp [hf])

omit [Algebra ℚ K] in
theorem subst_one (g : K⟦X⟧) (hg : HasSubst g) : (1 : K⟦X⟧).subst g=1 := by
  rw [← coe_substAlgHom hg (R := K),map_one]

theorem constantCoeff_expOf (g : K⟦X⟧) (hg : constantCoeff g=0) :
    constantCoeff (expOf g)=1 := by
  rw [expOf,constantCoeff_eq,constantCoeff_subst_of_constantCoeff_zero hg,
    constantCoeff_exp,map_one]

theorem derivative_expOf (g : K⟦X⟧) (hg : constantCoeff g=0) :
    PowerSeries.derivative (expOf g)=expOf g*PowerSeries.derivative g := by
  rw [expOf,derivative_subst (hasSubst_of_constant_zero g hg),derivative_exp]

theorem substituted_log_derivative_mul (f : K⟦X⟧) (hf : constantCoeff f=1) :
    (PowerSeries.derivative (PowerSeries.log K)).subst (f-1)*f=1 := by
  have hs := hasSubst_sub_one f hf
  have h := congrArg (fun s : K⟦X⟧ => s.subst (f-1))
    (derivative_log_mul_one_add_X (A := K))
  rw [subst_mul hs,subst_add hs,subst_one (f-1) hs,subst_X hs] at h
  convert h using 1; ring

theorem derivative_logOf_mul (f : K⟦X⟧) (hf : constantCoeff f=1) :
    PowerSeries.derivative (logOf f)*f=PowerSeries.derivative f := by
  rw [logOf_eq,derivative_subst (hasSubst_sub_one f hf),map_sub,derivative_one,sub_zero]
  calc
    ((PowerSeries.derivative (PowerSeries.log K)).subst (f-1)*PowerSeries.derivative f)*f
        = ((PowerSeries.derivative (PowerSeries.log K)).subst (f-1)*f)*PowerSeries.derivative f := by ring
    _ = PowerSeries.derivative f := by rw [substituted_log_derivative_mul f hf,one_mul]

theorem expOf_logOf (f : K⟦X⟧) (hf : constantCoeff f=1) : expOf (logOf f)=f := by
  have hs := hasSubst_sub_one f hf
  rw [expOf,logOf_eq,← subst_comp_subst_apply HasSubst.log hs,
    subst_exp_log,subst_add hs,subst_one (f-1) hs,subst_X hs]
  ring

theorem logOf_expOf (g : K⟦X⟧) (hg : constantCoeff g=0) : logOf (expOf g)=g := by
  have hs := hasSubst_of_constant_zero g hg
  rw [logOf_eq,expOf,← subst_one g hs,← subst_sub hs,
    ← subst_comp_subst_apply HasSubst.exp_sub_one hs,subst_log_exp_sub_one,subst_X hs]

theorem expOf_injective_on_zero_constant (g h : K⟦X⟧)
    (hg : constantCoeff g=0) (hh : constantCoeff h=0) (he : expOf g=expOf h) : g=h := by
  simpa only [logOf_expOf g hg,logOf_expOf h hh] using congrArg logOf he

theorem logOf_injective_on_one_constant (f g : K⟦X⟧)
    (hf : constantCoeff f=1) (hg : constantCoeff g=1) (he : logOf f=logOf g) : f=g := by
  simpa only [expOf_logOf f hf,expOf_logOf g hg] using congrArg expOf he

theorem logOf_product (f g : K⟦X⟧) (hf : constantCoeff f=1) (hg : constantCoeff g=1) :
    logOf (f*g)=logOf f+logOf g := by
  have hfg : constantCoeff (f*g)=1 := by simp [hf,hg]
  have hu : IsUnit (f*g) := isUnit_iff_constantCoeff.mpr (by simp [hfg])
  have : HasUniqueDiv K := .of_module_rat K
  apply PowerSeries.derivative.ext
  · apply hu.mul_right_cancel
    rw [derivative_logOf_mul (f*g) hfg,map_add]
    calc
      PowerSeries.derivative (f*g)
          = PowerSeries.derivative f*g+f*PowerSeries.derivative g := by
            simp only [Derivation.leibniz,smul_eq_mul]; ring
      _ = (PowerSeries.derivative (logOf f)*f)*g+f*(PowerSeries.derivative (logOf g)*g) := by
            rw [derivative_logOf_mul f hf,derivative_logOf_mul g hg]
      _ = (PowerSeries.derivative (logOf f)+PowerSeries.derivative (logOf g))*(f*g) := by ring
  · simp [constantCoeff_logOf,hf,hg,hfg]

theorem expOf_add (g h : K⟦X⟧) (hg : constantCoeff g=0) (hh : constantCoeff h=0) :
    expOf (g+h)=expOf g*expOf h := by
  apply logOf_injective_on_one_constant
  · apply constantCoeff_expOf; simp [hg,hh]
  · simp [constantCoeff_expOf,hg,hh]
  · rw [logOf_expOf (g+h) (by simp [hg,hh]),
      logOf_product (expOf g) (expOf h) (constantCoeff_expOf g hg) (constantCoeff_expOf h hh),
      logOf_expOf g hg,logOf_expOf h hh]

end NLAFormalLogExp
