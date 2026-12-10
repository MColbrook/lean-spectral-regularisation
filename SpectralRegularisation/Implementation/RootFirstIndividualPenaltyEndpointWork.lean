module

public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyExecutionWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPenaltyMeaningWork

@[expose] public section

/-! Original-input produced direction outputs supply every coefficient
guard and span. The actual first Ezero proxy and exact coefficient are
computed,with the complete prior history retained at its own snapshots.
This remains a called-branch helper,not a conditional update or Main. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPenalty
open DeterministicSpectralRegularisation
open scoped Matrix.Norms.L2Operator

theorem program_correct (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected initial : MachineState) (directionTicks : ℕ)
    (h : NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial directionTicks)
    (hCall : selected.indices 120190=1) :
    ∃ ticks final,execute program ticks {initial with pc:=0}=some final ∧ Halted program final ∧
      ticks ≤ clock n ∧ ticks ≤ 110*(n+1)^2 ∧
      Result n A delta seedProgram p selected initial final directionTicks := by
  obtain ⟨_,_,_,k,_,hSpans,_,_,_,_⟩:=NLARootFirstIndividualCall.called_certificate
    n A delta seedProgram p selected initial directionTicks h hCall
  have hd : 0 < initial.registers 90000 := by
    rw [h.reals.2 90000 (by decide) (by decide) (by decide),h.first_selection.saved_delta,
      ←h.first_selection.parameter_delta]
    exact p.delta_positive
  obtain ⟨t,ready,kernel,he,hh,ht,hClear,hePub,hhPub,hPub⟩:=actual_execution n
    {initial with pc:=0} rfl h.dimension hd
      (hSpans 110010 (by decide)).2 (hSpans 110011 (by decide)).2
  have hc : Cleared n initial ready:=hClear.input_pc_forget 0
  let final : MachineState:={kernel with pc:=size}
  have hpF : NLARootDirectPenaltyPublished.Result {ready with pc:=0} final:=
    published_output_pc hPub size
  rcases output_values hc hpF with ⟨h0,h1,h2,hBits,hFront,hE,hU,hV⟩
  rcases output_zero hc hpF with ⟨hZero,hMatrix,hCoefficient⟩
  have hResult : Result n A delta seedProgram p selected initial final directionTicks := by
    refine {
      direction:=h
      called:=hCall
      dimension:=h0
      right_rank:=h1
      left_rank:=h2
      bits:=hBits
      reference:=output_reference h hc hpF
      meanings:=output_meanings h hc hpF
      parameters:=output_parameter_words h hc hpF
      error_pointer:=hE
      column_pointer:=hU
      row_pointer:=hV
      frontier:=hFront
      zero_words:=hZero
      zero_matrix:=hMatrix
      coefficient:=hCoefficient
      exact_paper_coefficient:=?_
      memory:=?_
      metadata:=output_metadata hc hpF
      high_indices:=output_high_indices hc hpF
      reals:=output_reals hc hpF
      direction_words:=output_direction_words h hCall hc hpF
      published_trace:=?_ }
    · rw [hCoefficient]
      simp [NLARootLocalStagePotential.coefficient]
    · intro a ha
      rw [hFront] at ha
      exact output_memory hc hpF a ha
    · exact ⟨ready,kernel,hc.dimension,hc.error_pointer,hc.column_pointer,hc.row_pointer,
        hc.zero_words,hePub,hhPub,hPub,rfl,rfl,rfl⟩
  exact ⟨t,final,he,hh,ht,ht.trans (clock_bound n),hResult⟩

theorem exists_verified_literal_first_individual_penalty :
    ∃ (seedProgram code : Program) (K : ℝ),code=NLARootFirstIndividualCall.joinedProgram seedProgram ∧ 0<K ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ),
        2 ≤ n → 0 < delta → delta < 1/2 → ‖A‖ ≤ 1 →
        ∃ (selectionTicks normalizedTicks directionTicks : ℕ) (selected initial : MachineState)
            (p : NLARootLocalStagePotential.Parameters),
          execute (NLARootLiteralFirstSelection.program seedProgram) selectionTicks
            (initialState n A delta)=some selected ∧
          Halted (NLARootLiteralFirstSelection.program seedProgram) selected ∧
          NLARootLiteralFirstSelection.Result n A delta seedProgram p selected ∧
          NLARootLiteralFirstSelection.History n A delta seedProgram selected normalizedTicks selectionTicks ∧
          selectionTicks ≤ normalizedTicks+NLARootLiteralFirstSelection.extraClock n p.L ∧
          execute code (selectionTicks+1+(directionTicks+1+0)) (initialState n A delta)=some initial ∧
          Halted code initial ∧ NLARootFirstIndividualCall.Result n A delta seedProgram p selected initial directionTicks ∧
          directionTicks ≤ 20000*(n+1)^2+10 ∧
          ((selectionTicks+1+(directionTicks+1+0):ℕ):ℝ) ≤
            K*(n:ℝ)^3*(Real.log ((n:ℝ)/delta))^12 ∧
          (selected.indices 120190=1 →
            ∃ penaltyTicks final,execute program penaltyTicks {initial with pc:=0}=some final ∧
              Halted program final ∧ penaltyTicks ≤ clock n ∧ penaltyTicks ≤ 110*(n+1)^2 ∧
              Result n A delta seedProgram p selected initial final directionTicks) := by
  obtain ⟨seedProgram,code,K,hCode,hK,hRun⟩:=
    NLARootFirstIndividualCall.exists_verified_literal_first_individual_call
  refine ⟨seedProgram,code,K,hCode,hK,?_⟩
  intro n A delta hn hd hHalf hA
  obtain ⟨a,tn,d,selected,initial,p,heS,hhS,hSelection,hHistory,hSelClock,he,hh,hDirection,hDClock,hRate⟩:=
    hRun n A delta hn hd hHalf hA
  refine ⟨a,tn,d,selected,initial,p,heS,hhS,hSelection,hHistory,hSelClock,
    he,hh,hDirection,hDClock,hRate,?_⟩
  intro hCall
  exact program_correct n A delta seedProgram p selected initial d hDirection hCall

end NLARootFirstIndividualPenalty
end
