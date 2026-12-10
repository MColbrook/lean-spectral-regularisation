module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPositiveUpdateProgramWork

@[expose] public section

/-! Actual positive normalization, flag/diagonal publication and early
basis copyback. Intermediate stage facts are constructed output witnesses,
not assumptions about successful child execution. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPositiveUpdateExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorCore NLALocalIterationLowNumeratorLayout
open NLALocalIterationLowNumeratorPositiveUpdateProgram

structure Result (original : MachineState) (j q : ℕ) (initial final : MachineState) : Prop where
  core : Core original j q final
  stages : ∃ normalized : MachineState,NLALocalIterationLowNumeratorPositiveExecution.Result original j q initial normalized ∧
    NLALocalIterationLowNumeratorCopyBackCalls.Result original j q (original.indices 0)
      (NLALocalIterationLowNumeratorLayout.normalized (original.indices 0) (original.indices 1) (original.indices 31))
      (normalizedStar (original.indices 0) (original.indices 1) (original.indices 31))
      (basisStar (original.indices 0) (original.indices 1) (original.indices 31)+2*(j*original.indices 0)) normalized final

theorem result_output_pc {original initial final : MachineState} {j q : ℕ}
    (h : Result original j q initial final) (pc : ℕ) : Result original j q initial {final with pc:=pc} := by
  refine ⟨h.core.output_pc pc,?_⟩
  rcases h.stages with ⟨n,hn,hc⟩
  exact ⟨n,hn,⟨hc.toCore.output_pc pc,hc.words,hc.memory,hc.indices,hc.registers⟩⟩

theorem positiveUpdateProgram_correct (original : MachineState) (j q : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (h : Core original j q initial) (hj : j < original.indices 1)
    (hPositive : 0 < NLAVectorSquaredSumProgram.value (original.indices 0) 1
      (NLALocalIterationLowNumeratorLayout.residual (original.indices 0) (original.indices 1) (original.indices 31)) initial.memory) :
    ∃ ticks final,execute positiveUpdateProgram ticks initial=some final ∧ Halted positiveUpdateProgram final ∧
      ticks <= clock (original.indices 0) ∧ Result original j q initial final := by
  obtain ⟨tn,n,heN,hhN,htN,hN⟩:=NLALocalIterationLowNumeratorPositiveExecution.positiveProgram_correct original j q initial hp h hj hPositive
  obtain ⟨tc,c,heC,htC,hC⟩:=NLALocalIterationLowNumeratorCopyBackCalls.normalizedChain_correct original j q n hN.toCore hj
  have hResult : Result original j q initial c:=⟨hC.toCore,⟨n,hN,hC⟩⟩
  have hReset : {initial with pc:=0}=initial := by rw [←hp]
  let ticks:=tn+1+tc
  have hTrace : ChainExecution sources initial ticks c:=.cons _ _ initial n c tn tc (by simpa only [hReset] using heN) hhN heC
  refine ⟨ticks,{c with pc:=size},chain_executes initial c ticks hp hTrace,
    program_halted _ rfl,?_,result_output_pc hResult size⟩
  change tn <= 89*original.indices 0+134 at htN
  dsimp [ticks,clock]
  omega

end NLALocalIterationLowNumeratorPositiveUpdateExecution
end
