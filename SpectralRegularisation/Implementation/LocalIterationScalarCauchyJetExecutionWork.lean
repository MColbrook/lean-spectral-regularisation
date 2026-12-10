module

public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetTailWork
public import SpectralRegularisation.Implementation.LocalIterationScalarCauchyJetLogWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyAnalyticWork

@[expose] public section

/-! Whole actual nineteen-stage scalar Cauchy J/J' execution. The only
caller premises are pc0, actual source spans and actual query/pole
disjointness. Both polynomial jets, all six array calls, every pointer,
the successful trace and its literal logarithmic cost are derived here. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationScalarCauchyJetExecution
open DeterministicSpectralRegularisation NLAPolynomialDegree
  NLAUniformMatrixScheduler NLALocalIterationScalarCauchyJetProgram
  NLALocalIterationScalarCauchyJetData

theorem result_output_pc {initial final : MachineState}
    (h : NLALocalIterationScalarCauchyJetData.Result initial final) (pc : ℕ) :
    NLALocalIterationScalarCauchyJetData.Result initial {final with pc:=pc} :=
  ⟨h.count,h.value_pointer,h.derivative_pointer,h.final_frontier,h.values,h.derivatives,
    h.memory,h.indices,h.registers⟩

theorem cauchyJetProgram_correct (initial : MachineState) (hpc : initial.pc=0)
    (hBefore : SourcesBefore initial) (hAway : Away initial) :
    ∃ ticks final,execute cauchyJetProgram ticks initial=some final ∧
      Halted cauchyJetProgram final ∧ final.pc=size ∧
      ticks ≤ clock (order initial) (queries initial) ∧
      NLALocalIterationScalarCauchyJetData.Result initial final := by
  obtain ⟨tp,middle,hPrefix,htPrefix,hMiddle⟩:=
    NLALocalIterationScalarCauchyJetJets.jets_trace initial hBefore
  obtain ⟨tt,raw,hTail,htTail,hRaw⟩:=
    NLALocalIterationScalarCauchyJetTail.tail_trace initial middle hMiddle hAway
  have hTrace : ChainExecution sources initial (tp+tt) raw := by
    simpa only [List.take_append_drop] using
      NLALocalIterationCharpolyRootCache.chain_append hPrefix hTail
  let final:MachineState:={raw with pc:=size}
  refine ⟨tp+tt,final,chain_executes initial raw _ hpc hTrace,program_halted final rfl,rfl,?_,
    result_output_pc hRaw size⟩
  unfold clock
  omega

theorem cauchyJetProgram_with_logarithmic_clock (initial : MachineState) (hpc : initial.pc=0)
    (hBefore : SourcesBefore initial) (hAway : Away initial) :
    ∃ ticks final,execute cauchyJetProgram ticks initial=some final ∧
      Halted cauchyJetProgram final ∧ final.pc=size ∧
      ticks ≤ NLALocalIterationScalarCauchyJetLog.rateConstant*(order initial+queries initial+4)*
        (NLAFFTClientScalarLogBounds.logSize (order initial+queries initial+4))^5 ∧
      NLALocalIterationScalarCauchyJetData.Result initial final := by
  obtain ⟨ticks,final,he,hh,hpf,ht,hResult⟩:=cauchyJetProgram_correct initial hpc hBefore hAway
  exact ⟨ticks,final,he,hh,hpf,ht.trans (NLALocalIterationScalarCauchyJetLog.clock_bound _ _),hResult⟩

theorem exists_fixed_cauchy_jet : ∃ p : Program,∃ C : ℕ,0<C ∧
    ∀ initial : MachineState,initial.pc=0 → SourcesBefore initial → Away initial →
    ∃ ticks final,execute p ticks initial=some final ∧ Halted p final ∧
      ticks ≤ C*(order initial+queries initial+4)*
        (NLAFFTClientScalarLogBounds.logSize (order initial+queries initial+4))^5 ∧
      NLALocalIterationScalarCauchyJetData.Result initial final := by
  refine ⟨cauchyJetProgram,NLALocalIterationScalarCauchyJetLog.rateConstant,?_,?_⟩
  · unfold NLALocalIterationScalarCauchyJetLog.rateConstant
    omega
  · intro initial hp hBefore hAway
    obtain ⟨ticks,final,he,hh,hpf,ht,hResult⟩:=
      cauchyJetProgram_with_logarithmic_clock initial hp hBefore hAway
    exact ⟨ticks,final,he,hh,ht,hResult⟩

theorem Result.derivatives_genuine {initial final : MachineState}
    (h : NLALocalIterationScalarCauchyJetData.Result initial final) (hAway : Away initial)
    (j : ℕ) (hj : j<queries initial) :
    HasDerivAt (NLAScalarCauchyNumeratorAlgebra.cauchySum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial))
      (readComplex final.memory (final.indices 16) j) (queryWords initial j) := by
  rw [h.derivatives j hj]
  exact NLALocalIterationCauchyAnalytic.cauchySum_hasDerivAt _ _ _ _ _ (hAway j hj)

end NLALocalIterationScalarCauchyJetExecution
end
