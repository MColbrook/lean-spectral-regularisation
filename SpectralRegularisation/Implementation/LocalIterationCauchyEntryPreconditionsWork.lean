module

public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryCacheWork
public import SpectralRegularisation.Implementation.LocalIterationCauchyEntryBoundsWork

@[expose] public section

noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCauchyEntryPreconditions
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
  NLALocalIterationCauchyEntryProgram NLALocalIterationCauchyEntryData
  NLALocalIterationCauchyEntryCache NLALocalIterationCauchyEntryBounds

theorem sources_output_pc {initial : MachineState} (h : SourcesBefore initial) (pc : ℕ) :
    SourcesBefore {initial with pc:=pc} :=
  ⟨h.left_row,h.right_row,h.poles,h.left,h.right,h.query,
    h.value_output,h.derivative_output,h.outputs_separate⟩

theorem scalar_preconditions (initial : MachineState) (hBefore : SourcesBefore initial)
    (hAway : Away initial) :
    NLALocalIterationScalarCauchyJetData.SourcesBefore
      {run scalarAssignments initial with pc:=0} ∧
    NLALocalIterationScalarCauchyJetData.Away
      {run scalarAssignments initial with pc:=0} := by
  obtain ⟨hc,hN,hM,hP,hL,hR,hQ,hB⟩:=scalar_values initial
  let a:=run scalarAssignments initial
  have hV : valueTarget initial ≤ NLALocalIterationCauchyEntryData.frontier initial:=by
    have h:=hBefore.value_output
    omega
  have hLeft : leftSource initial+2*(order initial*leftRow initial)+2*order initial ≤
      NLALocalIterationCauchyEntryData.frontier initial := by
    have hr:=Nat.mul_le_mul_left (2*order initial) (Nat.succ_le_iff.mpr hBefore.left_row)
    have h:=hBefore.left.trans (min_le_left _ _)
    nlinarith only [hr,h,hV]
  have hRight : rightSource initial+2*(order initial*rightRow initial)+2*order initial ≤
      NLALocalIterationCauchyEntryData.frontier initial := by
    have hr:=Nat.mul_le_mul_left (2*order initial) (Nat.succ_le_iff.mpr hBefore.right_row)
    have h:=hBefore.right.trans (min_le_left _ _)
    nlinarith only [hr,h,hV]
  constructor
  · constructor
    · change a.indices 15+2*a.indices 0 ≤ a.indices 31
      rw [hP,hN,hB]
      exact (hBefore.poles.trans (min_le_left _ _)).trans hV
    · change a.indices 16+2*a.indices 0 ≤ a.indices 31
      rwa [hL,hN,hB]
    · change a.indices 17+2*a.indices 0 ≤ a.indices 31
      rwa [hR,hN,hB]
    · change a.indices 18+2*a.indices 1 ≤ a.indices 31
      rw [hQ,hM,hB]
      exact (hBefore.query.trans (min_le_left _ _)).trans hV
  · intro j hj i hi
    change readComplex a.memory (a.indices 18) j ≠ readComplex a.memory (a.indices 15) i
    rw [hQ,hP,run_memory scalarAssignments initial]
    exact hAway j (by simpa only [NLALocalIterationScalarCauchyJetData.queries,hM] using hj)
      i (by simpa only [NLALocalIterationScalarCauchyJetData.order,hN] using hi)

theorem scalar_functions (initial : MachineState) :
    NLALocalIterationScalarCauchyJetData.order (run scalarAssignments initial)=order initial ∧
    NLALocalIterationScalarCauchyJetData.queries (run scalarAssignments initial)=queries initial ∧
    NLALocalIterationScalarCauchyJetData.frontier (run scalarAssignments initial)=
      NLALocalIterationCauchyEntryData.frontier initial ∧
    NLALocalIterationScalarCauchyJetData.poleWords (run scalarAssignments initial)=poleWords initial ∧
    NLALocalIterationScalarCauchyJetData.leftWords (run scalarAssignments initial)=leftWords initial ∧
    NLALocalIterationScalarCauchyJetData.rightWords (run scalarAssignments initial)=rightWords initial ∧
    NLALocalIterationScalarCauchyJetData.queryWords (run scalarAssignments initial)=queryWords initial := by
  obtain ⟨hc,hN,hM,hP,hL,hR,hQ,hB⟩:=scalar_values initial
  refine ⟨hN,hM,hB,?_,?_,?_,?_⟩
  · funext i
    change readComplex (run scalarAssignments initial).memory
      ((run scalarAssignments initial).indices 15) i=_
    rw [hP,run_memory]
    rfl
  · funext i
    change readComplex (run scalarAssignments initial).memory
      ((run scalarAssignments initial).indices 16) i=_
    rw [hL,run_memory,readComplex_shift]
    rfl
  · funext i
    change readComplex (run scalarAssignments initial).memory
      ((run scalarAssignments initial).indices 17) i=_
    rw [hR,run_memory,readComplex_shift]
    rfl
  · funext i
    change readComplex (run scalarAssignments initial).memory
      ((run scalarAssignments initial).indices 18) i=_
    rw [hQ,run_memory]
    rfl

end NLALocalIterationCauchyEntryPreconditions
end

