module

public import SpectralRegularisation.Implementation.LocalIterationLowProjectionScaleLoopWork

@[expose] public section

/-! Actual in-place projection coefficient normalization. Nonnegative
flags and their separation are explicit internal premises to be produced
by the full thin factor, whose reviewed public boundary has only raw A. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationLowProjectionScaleExecution
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLALocalIterationLowProjectionScaleProgram NLALocalIterationLowProjectionScaleData
open NLALocalIterationLowProjectionScaleCache NLALocalIterationLowProjectionScaleLoop

theorem result_output_pc {count norms P : ℕ} {initial final : MachineState}
    (h : Result count norms P initial final) (pc : ℕ) : Result count norms P initial {final with pc:=pc} := by
  exact ⟨h.words,h.memory,h.indices,h.registers,by exact {h.inputs with}⟩

theorem scaleProgram_correct (count norms P : ℕ) (initial : MachineState) (hpc : initial.pc=0)
    (hi : Inputs count norms P initial) (hs : norms+count <= P)
    (hFlags : ∀ j : Fin count,0 <= initial.memory (norms+j.val)) :
    ∃ ticks final,execute scaleProgram ticks initial=some final ∧ Halted scaleProgram final ∧
      ticks <= clock count ∧ Result count norms P initial final := by
  let a:=run initialAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=program_correct initialAssignments {initial with pc:=0} rfl
  have hi0 : Inputs count norms P {initial with pc:=0}:=by exact {hi with}
  have hc : Cache count norms P 0 {a with pc:=0} := by
    have h:=initial_cache hi0
    exact {h with}
  have hp : Prefix count norms P 0 initial {a with pc:=0} := by
    have h:=initial_prefix count norms P {initial with pc:=0}
    exact {h with}
  obtain ⟨tl,l,heL,hhL,htL,hcL,hpL⟩:=loop_correct count norms P initial {a with pc:=0}
    rfl hc hp hs hFlags
  have hResult : Result count norms P initial l :=
    ⟨fun i=>hpL.words i i.isLt,hpL.memory,hpL.indices,hpL.registers,hcL.toInputs⟩
  let ticks:=4+1+(tl+1+0)
  have hTrace : ChainExecution sources initial ticks l :=
    .cons _ _ initial a l 4 _ heA hhA (.cons _ [] a l l tl 0 heL hhL (.nil l))
  refine ⟨ticks,{l with pc:=size},chain_executes initial l ticks hpc hTrace,
    scale_halted _ rfl,?_,result_output_pc hResult size⟩
  · dsimp [ticks,clock]
    omega

end NLALocalIterationLowProjectionScaleExecution
end
