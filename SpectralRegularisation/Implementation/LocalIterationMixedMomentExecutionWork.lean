module

public import SpectralRegularisation.Implementation.LocalIterationMixedMomentInitialWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentLoopWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentReturnWork
public import SpectralRegularisation.Implementation.LocalIterationMixedMomentStateFramesWork

@[expose] public section

/-! Complete literal raw quadratic-form evaluator. The initial cache,
every intermediate state and every execution/cost witness is constructed
from the raw input tables. Approximation/table production remains separate. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationMixedMomentExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationMixedMomentProgram NLALocalIterationMixedMomentExecutionData
open NLALocalIterationMixedMomentInitial NLALocalIterationMixedMomentLoop
open NLALocalIterationMixedMomentReturn

theorem evaluatorProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hC : initial.indices 15+2*(initial.indices 0*initial.indices 1) ≤ initial.indices 31)
    (hG : initial.indices 16+2*(initial.indices 0*(initial.indices 1*initial.indices 1)) ≤ initial.indices 31) :
    ∃ ticks final,execute evaluatorProgram ticks initial=some final ∧ Halted evaluatorProgram final ∧
      ticks ≤ clock (initial.indices 0) (initial.indices 1) ∧ Result initial final := by
  let a:=run initialAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct initialAssignments {initial with pc:=0} rfl
  have hc : Cache initial 0 {a with pc:=0} := by
    have h:=initial_cache {initial with pc:=0}
    exact {h with}
  have hp : Prefix initial 0 {a with pc:=0} := by
    have h:=initial_prefix {initial with pc:=0}
    exact {h with}
  obtain ⟨tl,l,heL,hhL,htL,hcL,hpL⟩:=loop_correct initial {a with pc:=0} rfl hc hp hC hG
  obtain ⟨raw,heR,hhR,hr⟩:=return_correct initial l hcL hpL
  let ticks:=35+1+(tl+1+(22+1+0))
  have hTrace : ChainExecution sources initial ticks raw:=
    .cons _ _ initial a raw 35 _ heA hhA
      (.cons _ _ a l raw tl _ heL hhL (.cons _ [] l raw raw 22 0 heR hhR (.nil raw)))
  refine ⟨ticks,{raw with pc:=size},chain_executes initial raw ticks hpc hTrace,
    evaluator_halted _ rfl,?_,?_⟩
  · dsimp [ticks,clock]
    omega
  · exact NLALocalIterationMixedMomentStateFrames.result_output_pc hr size

end NLALocalIterationMixedMomentExecution
end
