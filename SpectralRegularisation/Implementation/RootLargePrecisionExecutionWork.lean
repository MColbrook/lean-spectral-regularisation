module

/- One fixed245-entry prefix derives split parameters, the actual normalized
   derivative and its computed precision request from original polynomial words. -/
public import SpectralRegularisation.Implementation.RootLargePrecisionProgramWork
public import SpectralRegularisation.Implementation.RootLargeDerivativeExecutionWork
public import SpectralRegularisation.Implementation.RootPrecisionFramesWork
public import SpectralRegularisation.Implementation.RootPrecisionDomainWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootLargePrecisionExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSplitNumerics
  NLARootLargePrecisionProgram NLAHighDerivativeDomain NLARootPrecisionProgram NLARootPrecisionDomain

theorem preparationProgram_correct (m source arena b : ℕ) (hm : 200<m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hDisk : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena) (hB : initial.indices 4500=b)
    (hWords : ∀ i < m+1,readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final,execute preparationProgram ticks initial=some final ∧ Halted preparationProgram final ∧
      final.pc=sourceCode.length+precisionCode.length ∧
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
  obtain ⟨tp,prepared,hPrefix,hPrefixHalt,hPrefixPc,hPrefixClock,hPrefixCount,hPrefixDegree,hBase,hEnd,
      hM0,hG,hH,hL,hD,hScale,hQMonic,hQDegree,hQDisk,hOutput,hOriginal,hMemory,hHigh,hReal⟩ :=
    NLARootLargeDerivativeExecution.preparationProgram_correct m source arena hm p hMonic hDegree hDisk
      hSeparate initial hpc hM hSource hArena hWords
  let ready : MachineState := {prepared with pc:=sourceCode.length}
  have he0 : execute preparationProgram (tp+1) initial=some ready :=
    first_call initial prepared hpc tp hPrefix hPrefixHalt
  have hScalePos : 0<dilation m := by unfold dilation;omega
  have hChildPos := (derivative_degree_bounds m hm).1
  have hBReady : ready.indices 4500=b := (hHigh 4500 (by decide)).trans hB
  obtain ⟨tu,result,hPrec,hPrecHalt,hPrecPc,hPrecClock,hPaper,hBeta,hCount,hDegreeOut,hEta0,hEta250,hAccuracy,
      hPrecMemory,hInputs,hPrecHigh,hPrecReal⟩ :=
    NLARootPrecisionExecution.precisionProgram_correct m (derivativeDegree m) (dilation m) b hScalePos
      {ready with pc:=0} rfl hM0 hD hScale hBReady
  have hRetained := NLARootPrecisionFrames.precisionProgram_retained_parameters tu {ready with pc:=0} result hPrec
  let final : MachineState := {result with pc:=sourceCode.length+precisionCode.length}
  have he1 : execute preparationProgram (tu+1) ready=some final := second_call ready result rfl tu hPrec hPrecHalt
  have hFull : execute preparationProgram ((tp+1)+(tu+1)) initial=some final := by
    rw [execute_add,he0,Option.bind_some]
    exact he1
  have hAccuracyOut : final.registers 251=derivativeAccuracy m (dilation m) b := hAccuracy
  refine ⟨_,final,hFull,preparationProgram_halted final rfl,rfl,by omega,hCount,hDegreeOut,
    (hInputs 15 (by simp)).trans hBase,(hInputs 17 (by simp)).trans hEnd,
    ?_,?_,?_,?_,?_,?_,?_,hPaper,hBeta,hEta0,hEta250,hAccuracyOut,?_,?_,
    hQMonic,hQDegree,hQDisk,?_,?_,?_,?_,?_⟩
  · exact (hRetained 4400 (Or.inl ⟨by decide,by decide⟩)).trans hM0
  · exact (hRetained 4401 (Or.inl ⟨by decide,by decide⟩)).trans hG
  · exact (hRetained 4402 (Or.inl ⟨by decide,by decide⟩)).trans hH
  · exact (hRetained 4403 (Or.inl ⟨by decide,by decide⟩)).trans hL
  · exact (hRetained 4404 (Or.inl ⟨by decide,by decide⟩)).trans hD
  · exact (hRetained 4405 (Or.inl ⟨by decide,by decide⟩)).trans hScale
  · exact (hRetained 4500 (Or.inr rfl)).trans hBReady
  · rw [hAccuracyOut]
    exact derivativeAccuracy_positive m (dilation m) b hScalePos
  · change (1/2:ℝ)^(result.indices 4501)≤_
    rw [hBeta,hAccuracyOut]
    exact requested_coefficient_error m (derivativeDegree m) (dilation m) b hChildPos hScalePos
  · intro i hi
    change readComplex result.memory _ i=_
    rw [hPrecMemory]
    exact hOutput i hi
  · intro i hi
    change readComplex result.memory source i=_
    rw [hPrecMemory]
    exact hOriginal i hi
  · intro x hx
    change result.memory x=initial.memory x
    rw [hPrecMemory]
    exact hMemory x hx
  · intro i hi
    exact (hPrecHigh i hi).trans (hHigh i (by omega))
  · intro i hi
    exact (hPrecReal i hi).trans (hReal i (by omega))

end NLARootLargePrecisionExecution
end
