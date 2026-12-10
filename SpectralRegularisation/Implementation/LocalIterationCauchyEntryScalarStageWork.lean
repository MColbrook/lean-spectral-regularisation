module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryPreconditionsWork

@[expose] public section

/-! Actual metadata setup followed by the fixed scalar Cauchy program.
Every value, derivative, pointer, allocation and trace in this interface
is a conclusion of these two executed stages. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryScalarStage
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLAUniformMatrixScheduler NLALocalIterationCauchyEntryProgram
  NLALocalIterationCauchyEntryData NLALocalIterationCauchyEntryCache
  NLALocalIterationCauchyEntryPreconditions

structure Result (initial final : MachineState) : Prop where
  cache : Cache initial final
  value_pointer : final.indices 15=
    NLALocalIterationScalarCauchyJetProgram.valueBase (order initial) (queries initial)
      (NLALocalIterationCauchyEntryData.frontier initial)
  derivative_pointer : final.indices 16=
    NLALocalIterationScalarCauchyJetProgram.derivativeBase (order initial) (queries initial)
      (NLALocalIterationCauchyEntryData.frontier initial)
  final_frontier : final.indices 17=
    NLALocalIterationScalarCauchyJetProgram.finalEnd (order initial) (queries initial)
      (NLALocalIterationCauchyEntryData.frontier initial)
  values : ∀ j<queries initial,readComplex final.memory (final.indices 15) j=
    NLAScalarCauchyNumeratorAlgebra.cauchySum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j)
  derivatives : ∀ j<queries initial,readComplex final.memory (final.indices 16) j=
    NLALocalIterationCauchyDerivativeAlgebra.derivativeSum (order initial)
      (poleWords initial) (leftWords initial) (rightWords initial) (queryWords initial j)
  memory : ∀ x,x<NLALocalIterationCauchyEntryData.frontier initial ∨
    NLALocalIterationScalarCauchyJetProgram.finalEnd (order initial) (queries initial)
      (NLALocalIterationCauchyEntryData.frontier initial) ≤ x → final.memory x=initial.memory x
  indices : ∀ i,42110 ≤ i → (i<99000 ∨ 99100 ≤ i) →
    (i<112000 ∨ 112300 ≤ i) → (i<112620 ∨ 112700 ≤ i) →
    final.indices i=initial.indices i
  registers : ∀ i,32 ≤ i → final.registers i=initial.registers i

theorem scalar_trace (initial : MachineState) (hBefore : SourcesBefore initial) (hAway : Away initial) :
    ∃ ticks final,ChainExecution (sources.take 2) initial ticks final ∧
      ticks ≤ NLALocalIterationScalarCauchyJetProgram.clock (order initial) (queries initial)+15 ∧
      Result initial final := by
  let a:=run scalarAssignments {initial with pc:=0}
  obtain ⟨heA,hhA,hpA⟩:=program_correct scalarAssignments {initial with pc:=0} rfl
  obtain ⟨hc,hN0,hM0,hP0,hL0,hR0,hQ0,hB0⟩:=scalar_values {initial with pc:=0}
  have hCache : Cache initial a:=hc.initial_reset_pc
  obtain ⟨hBeforeA,hAwayA⟩:=scalar_preconditions {initial with pc:=0}
    (sources_output_pc hBefore 0) hAway
  obtain ⟨hN,hM,hB,hP,hL,hR,hQ⟩:=scalar_functions {initial with pc:=0}
  change NLALocalIterationScalarCauchyJetData.order {a with pc:=0}=order initial at hN
  change NLALocalIterationScalarCauchyJetData.queries {a with pc:=0}=queries initial at hM
  change NLALocalIterationScalarCauchyJetData.frontier {a with pc:=0}=
    NLALocalIterationCauchyEntryData.frontier initial at hB
  change NLALocalIterationScalarCauchyJetData.poleWords {a with pc:=0}=poleWords initial at hP
  change NLALocalIterationScalarCauchyJetData.leftWords {a with pc:=0}=leftWords initial at hL
  change NLALocalIterationScalarCauchyJetData.rightWords {a with pc:=0}=rightWords initial at hR
  change NLALocalIterationScalarCauchyJetData.queryWords {a with pc:=0}=queryWords initial at hQ
  obtain ⟨tc,raw,heC,hhC,hpC,htC,hC⟩:=
    NLALocalIterationScalarCauchyJetExecution.cauchyJetProgram_correct
      {a with pc:=0} rfl hBeforeA hAwayA
  have hCacheC : Cache initial raw:=hCache.transfer (fun i hi hj=>
    hC.indices i (by omega) (Or.inr (by omega)) (Or.inr (by omega)))
  have hmA : a.memory=initial.memory:=run_memory _ _
  let ticks:=13+1+(tc+1+0)
  have hTrace : ChainExecution (sources.take 2) initial ticks raw :=
    ChainExecution.cons _ _ initial a raw 13 _
      heA hhA (ChainExecution.cons _ [] a raw raw tc 0 heC hhC (ChainExecution.nil raw))
  have htC' : tc ≤ NLALocalIterationScalarCauchyJetProgram.clock (order initial) (queries initial) := by
    simpa only [hN,hM] using htC
  refine ⟨ticks,raw,hTrace,by dsimp [ticks];omega,hCacheC,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa only [hN,hM,hB] using hC.value_pointer
  · simpa only [hN,hM,hB] using hC.derivative_pointer
  · simpa only [hN,hM,hB] using hC.final_frontier
  · intro j hj
    have h:=hC.values j (by simpa only [hM] using hj)
    simpa only [hN,hM,hB,hP,hL,hR,hQ] using h
  · intro j hj
    have h:=hC.derivatives j (by simpa only [hM] using hj)
    simpa only [hN,hM,hB,hP,hL,hR,hQ] using h
  · intro x hx
    have h:=hC.memory x (by simpa only [hN,hM,hB] using hx)
    exact h.trans (congrFun hmA x)
  · intro i hi h99 h112 hout
    exact (hC.indices i hi h99 h112).trans
      (assignment_frame scalarAssignments (Or.inl rfl) {initial with pc:=0} i hi hout)
  · intro i hi
    exact (hC.registers i hi).trans (congrFun (run_reals scalarAssignments {initial with pc:=0}) i)

end NLALocalIterationCauchyEntryScalarStage
end

