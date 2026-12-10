module

public import SpectralRegularisation.Implementation.RootIndividualPolynomialRootInputWork

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace NLARootIndividualReference

def retainedRootLogConstant (F : ℕ) : ℝ :=
  (Nat.clog 2 (2^80+F+300)+19:ℕ)+120*((10:ℝ)/Real.log 2)+(12/11)*((8:ℝ)/Real.log 2)

/-- The actual root input logarithm can be charged to the dimension slack
of the checked root solver, retaining at most eleven powers of the level. -/
theorem retained_root_log_price {n L front : ℕ} (F : ℕ) (hL : 1≤L)
    (cap : front≤F*(n+1)^2*L^8) :
    ((n:ℝ)+1)^((19:ℝ)/10)*
      (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
        (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)^12≤
      retainedRootLogConstant F^12*((n:ℝ)+1)^2*(L:ℝ)^11 := by
  have two : 0<Real.log 2:=Real.log_pos (by norm_num)
  have bound:=retained_root_input_log F hL cap
  have budget :
      (NLARootRecursionLogSize.inputLog n (2*NLALocalIterationRootPrecisionProgram.requestedBits n L)
        (NLARootCirclePreparationProgram.workspaceEnd 2 n (front+2*(n+1))):ℝ)≤
      ((Nat.clog 2 (2^80+F+300)+19:ℕ):ℝ)+
        ((10:ℝ)/Real.log 2)*Real.log ((n:ℝ)+1)+((8:ℝ)/Real.log 2)*Real.log (L:ℝ):=by
    simpa only [Nat.cast_add,Nat.cast_one] using bound
  have n1 : 1≤(n:ℝ)+1:=by have:=Nat.cast_nonneg (α:=ℝ) n;linarith
  exact root_log_power_absorption n1 (by exact_mod_cast hL) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (div_nonneg (by norm_num) two.le) (div_nonneg (by norm_num) two.le) budget

end NLARootIndividualReference
end
