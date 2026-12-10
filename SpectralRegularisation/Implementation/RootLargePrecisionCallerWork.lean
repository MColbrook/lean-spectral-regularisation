module

/- Fetched caller preserving the complete checked original-source precision endpoint. -/
public import SpectralRegularisation.Implementation.RootLargePrecisionExecutionWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootLargePrecisionCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSplitNumerics
  NLARootLargePrecisionProgram NLAHighDerivativeDomain NLARootPrecisionProgram NLARootPrecisionDomain
  NLARootLargePrecisionExecution

theorem preparationProgram_in_caller (before after : Program) (stop : Instruction) (m source arena b : ℕ) (hm : 200<m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 4500=b)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute (embedProgram before preparationProgram after stop) ticks initial=some final ∧
      (embedProgram before preparationProgram after stop)[final.pc]?=some stop ∧
      final.pc=before.length+(sourceCode.length+precisionCode.length) ∧
      ticks ≤ 80*(m+1)+149+13*Nat.clog 2 (precisionB m b+4)+
        3*Nat.clog 2 (ceilInput (derivativeDegree m) (dilation m)) ∧
      final.indices 0=derivativeDegree m+1 ∧ final.indices 1=derivativeDegree m ∧
      final.indices 15=NLAHighDerivativeSetup.outputBase m arena ∧
      final.indices 17=NLAHighDerivativeSetup.workspaceEnd m arena ∧
      final.indices 4400=m ∧ final.indices 4401=lowerCount m ∧ final.indices 4402=upperCount m ∧
      final.indices 4403=derivativeOrder m ∧ final.indices 4404=derivativeDegree m ∧ final.indices 4405=dilation m ∧
      final.indices 4500=b ∧ final.indices 197=precisionB m b ∧
      final.indices 4501=childExponent m (derivativeDegree m) (dilation m) b ∧
      final.registers 0=NLARootRadiusEndpoints.threshold (precisionB m b) ∧
      final.registers 250=NLARootRadiusEndpoints.threshold (precisionB m b) ∧
      final.registers 251=derivativeAccuracy m (dilation m) b ∧ 0<final.registers 251 ∧
      (1/2:ℝ)^(final.indices 4501)≤(final.registers 251/(8*(derivativeDegree m:ℝ)))^(derivativeDegree m) ∧
      (normalizedDerivative p (derivativeOrder m)).Monic ∧
      (normalizedDerivative p (derivativeOrder m)).natDegree=derivativeDegree m ∧
      (∀ z : ℂ,(normalizedDerivative p (derivativeOrder m)).IsRoot z → ‖z‖ ≤ 1) ∧
      (∀ i < derivativeDegree m+1,readComplex final.memory (NLAHighDerivativeSetup.outputBase m arena) i=
        (normalizedDerivative p (derivativeOrder m)).coeff i) ∧
      (∀ i < m+1,readComplex final.memory source i=p.coeff i) ∧
      (∀ x,x<arena ∨ NLAHighDerivativeSetup.workspaceEnd m arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 4520 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 252 ≤ i → final.registers i=initial.registers i) := by
  let start : MachineState := {initial with pc:=0}
  obtain ⟨ticks,result,hRun,hHalt,hPc,hRest⟩ :=
    preparationProgram_correct m source arena b hm p hMonic hDegree hDisk hSeparate
      start rfl hM hSource hArena hB hWords
  have hStart : relocateState before.length start=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall := embedProgram_execute before preparationProgram after stop ticks start result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before preparationProgram after stop result hHalt,
    congrArg (before.length+·) hPc,hRest⟩

end NLARootLargePrecisionCaller
end
