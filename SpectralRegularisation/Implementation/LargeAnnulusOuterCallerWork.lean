module

public import SpectralRegularisation.Implementation.LargeAnnulusOuterExecutionWork

@[expose] public section

/-! Arbitrary fetched-stop caller for the complete ordinary outer controller.
This reuses the relocation architecture of LargeAnnulusChainCallerWork.
The stop remains unexecuted; every internal return/branch is already charged. -/
noncomputable section
set_option autoImplicit false
namespace NLALargeAnnulusOuterCaller
open Polynomial DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAComplexProjectionMemory NLALargeAnnulusOuterProgram NLALargeAnnulusOuterInitialization
  NLALargeAnnulusOuterRound NLALargeAnnulusOuterExecution

theorem success_pc_transfer {radix m B source arena : ℕ} {p : ℂ[X]}
    (pc : ℕ) (result : MachineState) (h : Success radix m B source arena p result) :
    Success radix m B source arena p {result with pc:=pc} := by
  obtain ⟨lastInput,hSuccess⟩:=h
  have hSelf : {lastInput with pc:=lastInput.pc}=lastInput := by cases lastInput;rfl
  have hInput : NLALargeAnnulusIteration.Success radix m B source arena p
      {lastInput with pc:=lastInput.pc} result := by rw [hSelf];exact hSuccess
  exact ⟨lastInput,NLALargeAnnulusChainCalls.success_pc_transfer lastInput.pc pc lastInput result hInput⟩

theorem outerProgram_in_caller {α : Type*} (before after : Program) (stop : Instruction)
    (radix m B polySource queryArena source frontier : ℕ)
    (hRadix : 2 ≤ radix) (hm : 200 < m) (p : ℂ[X])
    (hMonic : p.Monic) (hDegree : p.natDegree=m) (hUnit : ∀ z : ℂ,p.IsRoot z → ‖z‖ ≤ 1)
    (values : α → ℂ) (labels : List α) (hNorm : ∀ i ∈ labels,‖values i‖ ≤ 2)
    (hApprox : ∀ z : ℂ,((Polynomial.derivative)^[NLARootSplitNumerics.derivativeOrder m] p).IsRoot z →
      ∃ i ∈ labels,‖values i-z‖ ≤ NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ)))
    (initial : MachineState) (hpc : initial.pc=before.length) (hM : initial.indices 0=m)
    (hPoly : initial.indices 15=polySource) (hQuery : initial.indices 17=queryArena)
    (hB : initial.indices 197=B) (hN : initial.indices 18=labels.length)
    (hSource : initial.indices 19=source) (hFront : initial.indices 20=frontier)
    (hRead : ReadsComplex initial.memory source (labels.map values))
    (hFresh : source+2*labels.length ≤ frontier) (hPolyBefore : polySource+2*(m+1) ≤ frontier)
    (hQuerySpace : frontier+4*labels.length*NLALargeAnnulusOuterInitialization.budget labels.length ≤ queryArena)
    (hWords : ∀ j < m+1,readComplex initial.memory polySource j=p.coeff j)
    (hA : initial.registers 6001=NLARootRadiusEndpoints.threshold B/(100*((m+3 : ℕ):ℝ))) :
    ∃ ticks final,execute (embedProgram before (outerProgram radix) after stop) ticks initial=some final ∧
      (embedProgram before (outerProgram radix) after stop)[final.pc]?=some stop ∧
      final.pc=before.length+address radix 13 ∧ ticks ≤ outerClock radix m B labels.length ∧
      Metadata m B polySource queryArena labels.length final ∧
      Success radix m B polySource queryArena p final ∧
      (∀ x,x < frontier → final.memory x=initial.memory x) ∧
      (∀ j,31000 ≤ j → final.indices j=initial.indices j) ∧
      (∀ j,4800 ≤ j → final.registers j=initial.registers j) := by
  obtain ⟨ticks,result,hRun,hClock,hHalt,hResultPc,hMeta,hSuccess,hMemory,hIndex,hReals⟩:=
    outerProgram_correct radix m B polySource queryArena source frontier hRadix hm p
      hMonic hDegree hUnit values labels hNorm hApprox {initial with pc:=0} rfl
      hM hPoly hQuery hB hN hSource hFront hRead hFresh hPolyBefore hQuerySpace hWords hA
  have hStart : relocateState before.length {initial with pc:=0}=initial := by
    change {initial with pc:=before.length+0}=initial
    rw [Nat.add_zero,←hpc]
  have hCall:=embedProgram_execute before (outerProgram radix) after stop ticks {initial with pc:=0} result hRun
  rw [hStart] at hCall
  exact ⟨ticks,relocateState before.length result,hCall,
    embedProgram_halt_target before _ after stop result hHalt,
    congrArg (before.length+·) hResultPc,hClock,hMeta,
    success_pc_transfer (before.length+result.pc) result hSuccess,hMemory,hIndex,hReals⟩

end NLALargeAnnulusOuterCaller
end
