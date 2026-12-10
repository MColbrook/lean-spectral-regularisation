module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryTailWork

@[expose] public section

/-! One fixed actual rectangular-entry caller constructs its scalar
execution and two copy executions internally. The public raw contract
retains independent ranks, actual counter guards, full frames and literal
logarithmic cost. No full matrix loop or Main claim is made here. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLALocalIterationCauchyEntryProgram
  NLALocalIterationCauchyEntryData

theorem result_output_pc {initial final : MachineState}
    (h : NLALocalIterationCauchyEntryData.Result initial final) (pc : ℕ) :
    NLALocalIterationCauchyEntryData.Result initial {final with pc:=pc} :=
  ⟨h.final_frontier,h.values,h.derivatives,h.memory,h.indices,h.registers⟩

theorem entryProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hBefore : SourcesBefore initial) (hAway : Away initial) :
    ∃ ticks final,execute entryProgram ticks initial=some final ∧ Halted entryProgram final ∧
      final.pc=size ∧ ticks ≤ clock (order initial) (queries initial) ∧
      NLALocalIterationCauchyEntryData.Result initial final := by
  obtain ⟨tp,middle,hPrefix,htPrefix,hMiddle⟩:=
    NLALocalIterationCauchyEntryScalarStage.scalar_trace initial hBefore hAway
  obtain ⟨tt,raw,hTail,htTail,hRaw⟩:=
    NLALocalIterationCauchyEntryTail.tail_trace initial middle hBefore hMiddle
  have hTrace : ChainExecution sources initial (tp+tt) raw:=by
    simpa only [List.take_append_drop] using
      NLALocalIterationCharpolyRootCache.chain_append hPrefix hTail
  let final:MachineState:={raw with pc:=size}
  refine ⟨tp+tt,final,chain_executes initial raw _ hpc hTrace,
    program_halted final rfl,rfl,?_,result_output_pc hRaw size⟩
  unfold clock
  omega

theorem exists_fixed_entry : ∃ p : Program,∃ C : ℕ,0<C ∧
    ∀ initial : MachineState,initial.pc=0 → SourcesBefore initial → Away initial →
    ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
      ticks ≤ C*(order initial+queries initial+4)*
        (NLAFFTClientScalarLogBounds.logSize (order initial+queries initial+4))^5 ∧
      NLALocalIterationCauchyEntryData.Result initial final := by
  refine ⟨entryProgram,NLALocalIterationCauchyEntryBounds.rateConstant,?_,?_⟩
  · unfold NLALocalIterationCauchyEntryBounds.rateConstant
    omega
  · intro initial hp hb ha
    obtain ⟨ticks,final,he,hh,hpf,ht,hResult⟩:=entryProgram_correct initial hp hb ha
    exact ⟨ticks,final,he,hh,ht.trans (NLALocalIterationCauchyEntryBounds.clock_bound _ _),hResult⟩

end NLALocalIterationCauchyEntryExecution
end

