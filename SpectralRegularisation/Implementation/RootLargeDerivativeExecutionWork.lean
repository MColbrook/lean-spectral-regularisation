module

/- Complete large-degree preparation from original polynomial coefficients:
   both charged integer divisions, the high derivative and normalization. -/
public import SpectralRegularisation.Implementation.RootLargeDerivativeProgramWork
public import SpectralRegularisation.Implementation.RootSplitParameterExecutionWork
public import SpectralRegularisation.Implementation.HighDerivativeExecutionWork
public import SpectralRegularisation.Implementation.HighDerivativeRuntimeWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLARootLargeDerivativeExecution
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree NLARootSplitNumerics
  NLARootLargeDerivativeProgram NLAHighDerivativeDomain

theorem preparationProgram_correct (m source arena : ℕ) (hm : 200<m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m)
    (hDisk : ∀ z : ℂ, p.IsRoot z → ‖z‖ ≤ 1)
    (hSeparate : source+2*(m+1) ≤ arena)
    (initial : MachineState) (hpc : initial.pc=0) (hM : initial.indices 0=m)
    (hSource : initial.indices 15=source) (hArena : initial.indices 17=arena)
    (hWords : ∀ i < m+1, readComplex initial.memory source i=p.coeff i) :
    ∃ ticks final, execute preparationProgram ticks initial=some final ∧ Halted preparationProgram final ∧
      final.pc=parameterCode.length+derivativeCode.length ∧ ticks ≤ 80*(m+1)+101 ∧
      final.indices 0=derivativeDegree m+1 ∧ final.indices 1=derivativeDegree m ∧
      final.indices 15=NLAHighDerivativeSetup.outputBase m arena ∧
      final.indices 17=NLAHighDerivativeSetup.workspaceEnd m arena ∧
      final.indices 4400=m ∧ final.indices 4401=lowerCount m ∧ final.indices 4402=upperCount m ∧
      final.indices 4403=derivativeOrder m ∧ final.indices 4404=derivativeDegree m ∧ final.indices 4405=dilation m ∧
      (normalizedDerivative p (derivativeOrder m)).Monic ∧
      (normalizedDerivative p (derivativeOrder m)).natDegree=derivativeDegree m ∧
      (∀ z : ℂ, (normalizedDerivative p (derivativeOrder m)).IsRoot z → ‖z‖ ≤ 1) ∧
      (∀ i < derivativeDegree m+1, readComplex final.memory (NLAHighDerivativeSetup.outputBase m arena) i=
        (normalizedDerivative p (derivativeOrder m)).coeff i) ∧
      (∀ i < m+1, readComplex final.memory source i=p.coeff i) ∧
      (∀ x, x<arena ∨ NLAHighDerivativeSetup.workspaceEnd m arena ≤ x → final.memory x=initial.memory x) ∧
      (∀ i, 4420 ≤ i → final.indices i=initial.indices i) ∧
      (∀ i, 12 ≤ i → final.registers i=initial.registers i) := by
  obtain ⟨tp,parameters,hParam,hParamHalt,hParamPc,hParamClock,hParamBound,hCount,hOrder,
      hM0,hG,hH,hL,hD,hS,hPMem,hPReal,hPInput,hPHigh⟩ :=
    NLARootSplitParameterExecution.parameterProgram_correct m hm initial hpc hM
  have hFirst : execute preparationProgram (tp+1) initial=
      some {parameters with pc:=parameterCode.length} :=
    first_call initial parameters hpc tp hParam hParamHalt
  let ready : MachineState := {parameters with pc:=parameterCode.length}
  have hl : derivativeOrder m ≤ m := by
    have h := derivative_order_bounds m hm
    omega
  have hReadySource : ready.indices 15=source := (hPInput 15 (by simp)).trans hSource
  have hReadyArena : ready.indices 17=arena := (hPInput 17 (by simp)).trans hArena
  have hReadyWords : ∀ i < m+1, readComplex ready.memory source i=p.coeff i := by
    simpa only [ready,hPMem] using hWords
  obtain ⟨td,result,hDeriv,hDerivHalt,hDerivPc,hDerivClock,hNOut,hDOut,hBase,hEnd,
      hMonicOut,hDegreeOut,hDiskOut,hOutput,hOriginal,hMemory,hHigh,hReal⟩ :=
    NLAHighDerivativeExecution.derivativeProgram_correct m (derivativeOrder m) source arena hl p
      hMonic hDegree hDisk hSeparate {ready with pc:=0} rfl hCount hOrder hReadySource hReadyArena hReadyWords
  let final : MachineState := {result with pc:=parameterCode.length+derivativeCode.length}
  have hSecond : execute preparationProgram (td+1) ready=some final :=
    second_call ready result rfl td hDeriv hDerivHalt
  have hFull : execute preparationProgram ((tp+1)+(td+1)) initial=some final := by
    rw [execute_add,hFirst,Option.bind_some]
    exact hSecond
  have hLinear := NLAHighDerivativeRuntime.clock_le_linear m (derivativeOrder m)
  have hBound : (tp+1)+(td+1) ≤ 80*(m+1)+101 := by omega
  refine ⟨(tp+1)+(td+1),final,hFull,preparationProgram_halted final rfl,rfl,hBound,
    hNOut,hDOut,hBase,hEnd,?_,?_,?_,?_,?_,?_,hMonicOut,hDegreeOut,hDiskOut,
    hOutput,hOriginal,?_,?_,?_⟩
  · exact (hHigh 4400 (by decide)).trans hM0
  · exact (hHigh 4401 (by decide)).trans hG
  · exact (hHigh 4402 (by decide)).trans hH
  · exact (hHigh 4403 (by decide)).trans hL
  · exact (hHigh 4404 (by decide)).trans hD
  · exact (hHigh 4405 (by decide)).trans hS
  · intro x hx
    exact (hMemory x hx).trans (congrFun hPMem x)
  · intro i hi
    exact (hHigh i (by omega)).trans (hPHigh i hi)
  · intro i hi
    exact (hReal i hi).trans (congrFun hPReal i)

end NLARootLargeDerivativeExecution
end
