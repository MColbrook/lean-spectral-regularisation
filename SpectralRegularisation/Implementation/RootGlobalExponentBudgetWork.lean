module

public import SpectralRegularisation

@[expose] public section

/-! Exact rational exponent arithmetic and final logarithm absorption.
These lemmas use Mathlib's kernel-checked Real.log_le_rpow_div and rpow laws.
They do not assert that a spectral algorithm attains the input estimates.
The recursion, projector bounds, gap bounds and operation counts must still
be established for the actual ordinary program before applying these facts.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootGlobalExponentBudget

def alphaZero : ℝ := 947/1000
def alphaOne : ℝ := 39/50
def localOverheadExponent : ℝ := 545/576
def unabsorbedExponent : ℝ := 166479/25000
def exponentSlack : ℝ := 563/75000
def logBudget (R : ℝ) : ℝ := 7+Real.log R/Real.log 2
def logCubeConstant : ℝ := (7+1/((exponentSlack/3)*Real.log 2))^3

theorem recursion_dimension_exponent :
    alphaZero*alphaOne = (36933:ℝ)/50000 := by
  norm_num [alphaZero,alphaOne]

theorem top_exponent_margin : localOverheadExponent < alphaZero := by
  norm_num [localOverheadExponent,alphaZero]

theorem depth_one_cost_exponent :
    alphaZero*(3+localOverheadExponent-alphaOne)=(43176571:ℝ)/14400000 := by
  norm_num [alphaZero,alphaOne,localOverheadExponent]

theorem depth_one_cost_below_cubic :
    alphaZero*(3+localOverheadExponent-alphaOne)<3 := by
  norm_num [alphaZero,alphaOne,localOverheadExponent]

theorem terminal_cost_exponent :
    4*alphaZero*alphaOne=(36933:ℝ)/12500 := by
  norm_num [alphaZero,alphaOne]

theorem terminal_cost_below_cubic : 4*alphaZero*alphaOne<3 := by
  norm_num [alphaZero,alphaOne]

theorem projector_first_contribution :
    (5-alphaZero)/2=(4053:ℝ)/2000 := by
  norm_num [alphaZero]

theorem projector_second_contribution :
    alphaZero*(5-alphaOne)/2=(199817:ℝ)/100000 := by
  norm_num [alphaZero,alphaOne]

theorem projector_terminal_contribution :
    (3:ℝ)/2*alphaZero*alphaOne=(110799:ℝ)/100000 := by
  norm_num [alphaZero,alphaOne]

theorem projector_total_exponent :
    (5-alphaZero)/2+alphaZero*(5-alphaOne)/2+(3:ℝ)/2*alphaZero*alphaOne=
      (256633:ℝ)/50000 := by
  norm_num [alphaZero,alphaOne]

theorem first_gap_exponent :
    2-alphaZero/2=(3053:ℝ)/2000 := by
  norm_num [alphaZero]

theorem second_gap_exponent :
    alphaZero*(2-alphaOne/2)=(152467:ℝ)/100000 := by
  norm_num [alphaZero,alphaOne]

theorem second_gap_below_first : alphaZero*(2-alphaOne/2)<2-alphaZero/2 := by
  norm_num [alphaZero,alphaOne]

theorem terminal_gap_below_first : alphaZero*alphaOne<2-alphaZero/2 := by
  norm_num [alphaZero,alphaOne]

theorem ratio_unabsorbed_exponent :
    (256633:ℝ)/50000+3053/2000=unabsorbedExponent := by
  norm_num [unabsorbedExponent]

theorem exponent_slack_positive : 0<exponentSlack := by
  norm_num [exponentSlack]

theorem final_exponent_identity :
    unabsorbedExponent+exponentSlack=(20:ℝ)/3 := by
  norm_num [unabsorbedExponent,exponentSlack]

theorem logCubeConstant_positive : 0<logCubeConstant := by
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have heps : 0<exponentSlack/3 := div_pos exponent_slack_positive (by norm_num)
  unfold logCubeConstant
  positivity

theorem logBudget_nonnegative {R : ℝ} (hR : 1≤R) : 0≤logBudget R := by
  have hlog : 0≤Real.log R := Real.log_nonneg hR
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  unfold logBudget
  positivity

theorem log_cube_absorption {R : ℝ} (hR : 1≤R) :
    (logBudget R)^3≤logCubeConstant*R^exponentSlack := by
  let eps : ℝ := exponentSlack/3
  let D : ℝ := 7+1/(eps*Real.log 2)
  have heps : 0<eps := div_pos exponent_slack_positive (by norm_num)
  have htwo : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hR0 : 0≤R := le_trans (by norm_num) hR
  have hP : 1≤R^eps := Real.one_le_rpow hR (le_of_lt heps)
  have hlog : Real.log R≤R^eps/eps := Real.log_le_rpow_div hR0 heps
  have hb : logBudget R≤D*R^eps := by
    calc
      logBudget R≤7+(R^eps/eps)/Real.log 2 :=
        by simpa only [logBudget,add_comm] using
          add_le_add_left (div_le_div_of_nonneg_right hlog (le_of_lt htwo)) 7
      _ ≤ 7*R^eps+(R^eps/eps)/Real.log 2 := by linarith
      _ = D*R^eps := by
        dsimp [D]
        field_simp
        <;> ring
  have hc : (logBudget R)^3≤(D*R^eps)^3 := by
    have hn := logBudget_nonnegative hR
    gcongr
  have hp : (R^eps)^3=R^exponentSlack := by
    rw [← Real.rpow_mul_natCast hR0]
    norm_num [eps]
  calc
    (logBudget R)^3≤(D*R^eps)^3 := hc
    _ = D^3*(R^eps)^3 := by ring
    _ = logCubeConstant*R^exponentSlack := by rw [hp]; rfl

theorem absorb_final_ratio {R L ratio C : ℝ} (hR : 1≤R)
    (hL : 0≤L) (hLb : L≤logBudget R) (hC : 0≤C)
    (hRatio : ratio≤C*R^unabsorbedExponent*L^3) :
    ratio≤(C*logCubeConstant)*R^((20:ℝ)/3) := by
  have hR0 : 0<R := lt_of_lt_of_le (by norm_num) hR
  have hpower : 0≤C*R^unabsorbedExponent :=
    mul_nonneg hC (Real.rpow_nonneg (le_of_lt hR0) _)
  have hLc : L^3≤(logBudget R)^3 := by gcongr
  calc
    ratio≤C*R^unabsorbedExponent*L^3 := hRatio
    _ ≤ C*R^unabsorbedExponent*(logBudget R)^3 :=
      mul_le_mul_of_nonneg_left hLc hpower
    _ ≤ C*R^unabsorbedExponent*(logCubeConstant*R^exponentSlack) :=
      mul_le_mul_of_nonneg_left (log_cube_absorption hR) hpower
    _ = (C*logCubeConstant)*R^((20:ℝ)/3) := by
      rw [← final_exponent_identity,Real.rpow_add hR0]
      ring

end NLARootGlobalExponentBudget
end
