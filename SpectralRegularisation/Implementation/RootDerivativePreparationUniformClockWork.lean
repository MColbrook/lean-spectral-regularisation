module

public import SpectralRegularisation.Implementation.RootDerivativePreparationExecutionWork
public import SpectralRegularisation.Implementation.RootQueryUniformClockWork

@[expose] public section

/-! Uniform bound for the existing fixed derivative-preparation clock.
The source clock includes all actually charged preparation steps. These
proof-only estimates assume no execution, future trace or cost certificate.
Existing ceil-log and query-scale lemmas are attributed zero-credit reuse.
The fixed coefficient is chosen before every runtime degree and precision.
-/
noncomputable section
set_option autoImplicit false
namespace NLARootDerivativePreparationUniformClock
open NLARootPrecisionProgram NLARootPrecisionDomain NLARootSplitNumerics
  NLARootQueryUniformClock

theorem ceilInput_clog_scale (m B : ℕ) :
    Nat.clog 2 (ceilInput (derivativeDegree m) (dilation m)) ≤ 12+2*scale m B := by
  have hRaw:=ceilInput_depth_bound (derivativeDegree m) (dilation m)
  have hd : derivativeDegree m≤m := Nat.sub_le _ _
  have hD:=count_clog m B (derivativeDegree m) hd
  have hS : Nat.clog 2 (dilation m)≤scale m B := by
    dsimp only [dilation,scale]
    omega
  omega

theorem preparation_clock (m bits : ℕ) :
    (NLARootDerivativePreparationExecution.preparationClock m bits:ℝ) ≤
      400*work m*(scale m (precisionB m bits):ℝ)^2 := by
  let B:=precisionB m bits
  have hQ:=ceilInput_clog_scale m B
  have hB:=(precision_clog m B).1
  have hClockNat : NLARootDerivativePreparationExecution.preparationClock m bits ≤
      80*(m+1)+19*scale m B+279 := by
    dsimp only [NLARootDerivativePreparationExecution.preparationClock]
    change 80*(m+1)+243+13*Nat.clog 2 (B+4)+
      3*Nat.clog 2 (ceilInput (derivativeDegree m) (dilation m)) ≤ _
    omega
  have hClock : (NLARootDerivativePreparationExecution.preparationClock m bits:ℝ) ≤
      80*((m+1:ℕ):ℝ)+19*(scale m B:ℝ)+279 := by exact_mod_cast hClockNat
  have hMass:=work_scale m B
  calc
    _ ≤ 80*((m+1:ℕ):ℝ)+19*(scale m B:ℝ)+279 := hClock
    _ ≤ 400*work m*(scale m B:ℝ)^2 := by
      nlinarith only [hMass.1,hMass.2.1,hMass.2.2]

theorem exists_uniform_preparation_clock : ∃ C : ℝ,0<C ∧ ∀ m bits : ℕ,200<m →
    (NLARootDerivativePreparationExecution.preparationClock m bits:ℝ) ≤
      C*work m*(scale m (precisionB m bits):ℝ)^2 := by
  exact ⟨400,by norm_num,fun m bits _=>preparation_clock m bits⟩

end NLARootDerivativePreparationUniformClock
end
