module

public import SpectralRegularisation.Implementation.LocalIterationLowNumeratorPaddedGSProgramWork

@[expose] public section

/-! Full actual raw padded GS execution. Only pc0 and the ordinary source
span are inputs; no factor, rank, squared norm, zero memory, orthogonality,
successful trace or loop-preservation witness is supplied. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowNumeratorPaddedGSExecution
open DeterministicSpectralRegularisation NLAUniformMatrixScheduler
open NLALocalIterationLowNumeratorPaddedGSProgram NLALocalIterationLowNumeratorGSData
open NLALocalIterationLowNumeratorGSState

theorem paddedProgram_correct (initial : MachineState) (hp : initial.pc=0)
    (hSource : initial.indices 15+2*(initial.indices 0*initial.indices 1) <= initial.indices 31) :
    ∃ ticks final,execute paddedProgram ticks initial=some final ∧ Halted paddedProgram final ∧
      ticks <= clock (initial.indices 0) (initial.indices 1) ∧ Invariant initial (initial.indices 1) final := by
  obtain ⟨ti,i,heI,hhI,htI,hI⟩:=NLALocalIterationLowNumeratorInitializationExecution.initializeProgram_correct initial hp
  have hInitial:=NLALocalIterationLowNumeratorGSInitial.invariant_of_initialized hI
  obtain ⟨tl,l,heL,hhL,htL,hL⟩:=NLALocalIterationLowNumeratorGSLoop.loopProgram_correct
    initial {i with pc:=0} rfl (invariant_pc hInitial 0) hSource
  have hReset : {initial with pc:=0}=initial:=by rw [←hp]
  let ticks:=ti+1+(tl+1+0)
  have hTrace : ChainExecution sources initial ticks l:=
    .cons _ _ initial i l ti _ (by simpa only [hReset] using heI) hhI
      (.cons _ [] i l l tl 0 heL hhL (.nil l))
  refine ⟨ticks,{l with pc:=size},chain_executes initial l ticks hp hTrace,
    program_halted _ rfl,?_,invariant_pc hL size⟩
  dsimp [ticks,clock]
  omega

theorem factor_of_complete {original final : MachineState}
    (h : Invariant original (original.indices 1) final) :
    sourceMatrix original=basis original final*coefficients original final := by
  funext i j
  have hc:=congrFun (h.reconstruction j j.isLt) i
  simpa only [NLALocalIterationLowNumeratorFactorization.matApply,Matrix.mul_apply] using hc

end NLALocalIterationLowNumeratorPaddedGSExecution
end
