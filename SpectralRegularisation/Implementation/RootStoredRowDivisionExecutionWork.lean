module

public import SpectralRegularisation.Implementation.RootStoredRowDivisionLoopWork

@[expose] public section

/-! The full actual rectangular row-division endpoint with the exact
independently approved header. Every stored positive factor, source
word, register frame and charged clock is linked to actual execution. -/
noncomputable section
set_option autoImplicit false
namespace NLARootStoredRowDivision
open DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler

theorem result_output_pc {rows cols source factors : ℕ} {initial final : MachineState}
    (h : Result rows cols source factors initial final) (pc : ℕ) :
    Result rows cols source factors initial {final with pc:=pc} := by
  exact ⟨h.words,h.memory,h.indices,h.reals,by exact {h.inputs with}⟩

theorem program_correct (rows cols source factors : ℕ) (initial : MachineState)
    (hp : initial.pc=0) (hInputs : Inputs rows cols source factors initial)
    (hSeparate : factors+2*rows ≤ source)
    (hPositive : ∀ i : Fin rows,0 < initial.memory (factors+2*i.val)) :
    ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
      ticks ≤ clock rows cols ∧ ticks ≤ 100*(rows+1)*(cols+1) ∧
      Result rows cols source factors initial final := by

  let a:=run initialAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,_⟩:=NLANaturalIndexCode.program_correct initialAssignments {initial with pc:=0} rfl
  have hi0 : Inputs rows cols source factors {initial with pc:=0} := by exact {hInputs with}
  have hc : Cache rows cols source factors 0 {a with pc:=0} := by
    have h:=initial_cache hi0
    exact {h with}
  have hp0 : Prefix rows cols source factors 0 initial {a with pc:=0} := by
    have h:=initial_prefix rows cols source factors {initial with pc:=0}
    exact {h with}
  obtain ⟨tl,l,heL,hhL,htL,hcL,hpL⟩:=loop_correct rows cols source factors initial
    {a with pc:=0} rfl hc hp0 hSeparate hPositive
  have hResult : Result rows cols source factors initial l :=
    ⟨fun i _j=>hpL.words i i.isLt _j,hpL.memory,(fun i hi ho=>hpL.indices i ⟨hi,ho⟩),hpL.reals,hcL.toInputs⟩
  let ticks:=4+1+(tl+1+0)
  have hTrace : ChainExecution sources initial ticks l :=
    .cons _ _ initial a l 4 _ heA hhA (.cons _ [] a l l tl 0 heL hhL (.nil l))
  have he:=NLARootChargedChainEndpoint.chain_executes sources size (by simp [sources])
    initial l ticks hp hTrace
  have hBound : ticks ≤ clock rows cols := by dsimp [ticks,clock];omega
  refine ⟨ticks,{l with pc:=size},he,program_halted _ rfl,hBound,
    hBound.trans (clock_bound rows cols),result_output_pc hResult size⟩

end NLARootStoredRowDivision
end
