module

public import SpectralRegularisation.Implementation.RootTerminalFixedRootPriceWork
public import SpectralRegularisation.Implementation.RootIndividualVariableRootPriceWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootTerminalClock
open NLARootLocalStagePotential NLARootIndividualReference

def uniformRootCoefficient (F : ℕ) : ℝ :=
  abs rootFixedCoefficient+NLARootRecursionLogBudget.rootCoefficient*retainedRootLogConstant F^12

theorem uniform_root_charge (p : Parameters) (F front : ℕ)
    (cap : front≤F*(p.n+1)^2*p.L^8) :
    rootCharge p.n p.L front≤uniformRootCoefficient F*((p.n:ℝ)+1)^2*(p.L:ℝ)^11 := by
  let v:=(NLARootRecursionLogSize.inputLog p.n (2*NLALocalIterationRootPrecisionProgram.requestedBits p.n p.L)
    (NLARootCirclePreparationProgram.workspaceEnd 2 p.n (front+2*(p.n+1))):ℝ)^12
  have var : rootVariable p.n*v≤(NLARootRecursionLogBudget.rootCoefficient*retainedRootLogConstant F^12)*
      ((p.n:ℝ)+1)^2*(p.L:ℝ)^11 :=retained_variable_root_price F _ NLARootRecursionLogBudget.root_coefficient_positive.le p.level_positive cap
  have lv : (1:ℝ)≤p.L:=by exact_mod_cast p.level_positive
  have l:=pow_le_pow_right₀ lv (by decide : 5≤11)
  have a:=mul_le_mul_of_nonneg_right (le_abs_self rootFixedCoefficient) (sq_nonneg ((p.n:ℝ)+1))
  have b:=mul_le_mul a l (pow_nonneg (by linarith : (0:ℝ)≤p.L) 5)
    (mul_nonneg (abs_nonneg rootFixedCoefficient) (sq_nonneg _))
  have fx:=(terminal_root_fixed p).trans b
  have eq : rootCharge p.n p.L front=rootFixed p.n+rootVariable p.n*v:=by
    simp only [rootCharge,rootFixed,rootVariable,v];ring
  rw [eq];unfold uniformRootCoefficient
  nlinarith only [fx,var]

#print axioms uniform_root_charge
end NLARootTerminalClock
end
