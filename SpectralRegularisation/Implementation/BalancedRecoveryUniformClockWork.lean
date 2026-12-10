module

public import SpectralRegularisation.Implementation.BalancedRecoveryClockStagesWork
public import SpectralRegularisation.Implementation.BalancedRecoveryReservedBranchesWork

@[expose] public section

/-! A single scalar and a single executable factor program, fixed before all
runtime degree, split, precision, coefficients, addresses and scratch words. -/
noncomputable section
set_option autoImplicit false
namespace NLABalancedRecoveryUniformClock
open NLABalancedRecoveryClockGeometry NLABalancedRecoveryClockLeaves
  NLABalancedRecoveryClockStages

def clockConstant : ℝ := 1000000000*baseConstant
def bound (m bits : ℕ) : ℝ := clockConstant*(logSize m bits:ℝ)^3*mass m
def recoveryProgram : DeterministicSpectralRegularisation.Program :=
  NLABalancedRecoveryReservedOutput.recoveryProgram 4 2

theorem constant_positive : 0<clockConstant := by
  unfold clockConstant
  have h:=base_bounds.1
  positivity

theorem bound_eq (m bits : ℕ) : bound m bits=1000000000*cubic m bits := by
  unfold bound clockConstant cubic unit;ring

theorem circle_clock_bound (m bits k : ℕ) (hm : 2 ≤ m) (hk : k ≤ m) :
    NLABalancedRecoveryLaurentExecution.laurentBudget 4 2 m bits+
      (NLARootCirclePreparationExecution.preparationClock 4 m+
        (32*k+60+NLABalancedRecoveryExpReverseProgram.rootClock 4 k)+
        (NLARootCirclePreparationExecution.preparationClock 4 k+30)+25+
          NLABalancedRecoveryQuotientProgram.rootClock 4 m k:ℕ) ≤ bound m bits := by
  have hL:=laurent_bound m bits hm
  have hF:=preparation_bound m bits m hm (by omega)
  have hB:=preparation_bound m bits k hm hk
  have hE:=exp_reverse_bound m bits k hm hk
  have hQ:=quotient_bound m bits k hm hk
  obtain ⟨hU,hmU,hLog⟩:=unit_bounds m bits hm
  obtain ⟨hUL,hLL,hLS,hSC,h1C⟩:=scale_bounds m bits hm
  have hk' : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hk
  rw [bound_eq]
  push_cast
  linarith

theorem cluster_clock_bound (m bits k : ℕ) (hm : 2 ≤ m) (hk : k ≤ m) :
    (NLARootCirclePreparationExecution.preparationClock 4 k+8*(k+1)+69+
      NLABalancedRecoveryQuotientProgram.rootClock 4 m k:ℕ) ≤ bound m bits := by
  have hB:=preparation_bound m bits k hm hk
  have hQ:=quotient_bound m bits k hm hk
  obtain ⟨hU,hmU,hLog⟩:=unit_bounds m bits hm
  obtain ⟨hUL,hLL,hLS,hSC,h1C⟩:=scale_bounds m bits hm
  have hk' : (k:ℝ) ≤ (m:ℝ) := by exact_mod_cast hk
  rw [bound_eq]
  push_cast
  linarith

theorem exponent_below_global : (3/2:ℝ)<19/10 := by norm_num

end NLABalancedRecoveryUniformClock
end
