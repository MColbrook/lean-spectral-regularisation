module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilExecutionWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilMeaningWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPencilTransferWork

@[expose] public section

/-! The four approved source-first statements now consume only the actual
produced first-individual penalty Result. Polynomial data and all required
domain/frame facts are internally recovered from its retained history. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

theorem Result.output_pc {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial final : MachineState} {ticks : ℕ}
    (h : Result n A delta seedProgram p selected directions initial final ticks) (pc : ℕ) :
    Result n A delta seedProgram p selected directions initial {final with pc:=pc} ticks := by
  rcases h with ⟨hPrior,hD,hR,hL,hBits,hRef,hMean,hParam,hY,hYW,hP,hP1,hQ,hS,hF,hG,
    hPS,hP1S,hQS,hPW,hP1W,hQW,hPencil,hM,hDeg,hSep,hStrict,hLeft,hRight,hNZ,hC,hCZ,
    hDirs,hMeta,hI,hReal,hMem⟩
  refine ⟨hPrior,hD,hR,hL,hBits,?_,?_,?_,hY,hYW,hP,hP1,hQ,hS,hF,hG,hPS,hP1S,hQS,
    hPW,hP1W,hQW,hPencil,hM,hDeg,hSep,hStrict,hLeft,hRight,hNZ,hC,hCZ,hDirs,hMeta,hI,hReal,hMem⟩
  · exact hRef.transfer (fun _ _=>rfl) le_rfl (fun _ _=>rfl)
  · exact {hMean with}
  · exact {hParam with}

theorem program_correct (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected directions initial : MachineState) (directionTicks : ℕ)
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial directionTicks) :
    ∃ ticks final,execute program ticks {initial with pc:=0}=some final ∧ Halted program final ∧
      ticks ≤ clock n ∧ Result n A delta seedProgram p selected directions initial final directionTicks := by
  have hNorm (i : ℕ) (hi : i < n) :
      ‖NLAPolynomialDegree.readComplex initial.memory (initial.indices 120004) i‖ ≤ 2 :=
    h.reference.node_norm ⟨i,hi⟩
  obtain ⟨t,tp,conjugated,kernel,he,hh,ht,hc0,hp0⟩:=actual_execution n
    {initial with pc:=0} rfl h.dimension h.reference.nodes_span
    (penalty_direction_spans h 110012 (by decide)) (penalty_direction_spans h 110013 (by decide)) hNorm
  have hc : Conjugated n initial conjugated:={hc0 with}
  have hp : PairOutput n initial conjugated kernel tp:=hp0
  obtain ⟨h0,h1,h2,hBits,hY,hP,hP1,hQ,hS,hFront⟩:=returned_values h.dimension hc hp
  obtain ⟨hPWords,hP1Words,hQWords⟩:=returned_polynomial_words h hc hp
  have hLayout:=coefficient_layout n (initial.indices 31)
  have hn : 0 < n := by
    have hOrder:=p.order
    rw [h.direction.first_selection.parameter_n] at hOrder
    omega
  have hCoefficient:=returned_coefficient hc hp
  have hResult : Result n A delta seedProgram p selected directions initial (returned kernel) directionTicks := by
    refine {
      prior:=h
      dimension:=h0
      right_rank:=h1
      left_rank:=h2
      bits:=hBits
      reference:=returned_reference h hc hp
      meanings:=returned_meanings h hc hp
      parameters:=returned_parameters h hc hp
      conjugate_pointer:=hY
      conjugate_words:=returned_conjugate_words h.dimension hc hp
      p_pointer:=hP
      p1_pointer:=hP1
      q_pointer:=hQ
      live_pointer:=hS
      frontier:=hFront
      growth:=returned_growth h.dimension hc hp
      p_span:=?_
      p1_span:=?_
      q_span:=?_
      p_words:=?_
      p1_words:=?_
      q_words:=?_
      pencil:=returned_pencil h hc hp
      monic:=(p_properties n initial).1
      degree:=(p_properties n initial).2
      separable:=h.reference.simple
      strict:=q_degree n initial hn
      left_coordinates:=(penalty_coordinate_meaning h).1
      right_coordinates:=(penalty_coordinate_meaning h).2
      coordinates_nonzero:=penalty_coordinate_nonzero h
      coefficient:=hCoefficient
      coefficient_zero:=hCoefficient.trans h.coefficient
      direction_words:=returned_direction_words h hc hp
      metadata:=returned_metadata hc hp
      indices:=returned_indices hc hp
      reals:=returned_reals hc hp
      memory:=returned_memory hc hp }
    · rw [hP,hFront]
      exact hLayout.2.1
    · rw [hP1,hFront]
      exact hLayout.2.2.1
    · rw [hQ,hFront]
      exact hLayout.2.2.2
    · rw [hP]
      exact hPWords
    · rw [hP1]
      exact hP1Words
    · rw [hQ]
      exact hQWords
  exact ⟨t,{returned kernel with pc:=size},he,hh,ht,hResult.output_pc size⟩

theorem exists_fixed_first_individual_pencil :
    ∃ code : Program,code=program ∧
      ∀ (n : ℕ) (A : CMatrix n) (delta : ℝ) (seedProgram : Program)
        (p : NLARootLocalStagePotential.Parameters) (selected directions initial : MachineState) (directionTicks : ℕ),
      NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial directionTicks →
        ∃ ticks final,execute code ticks {initial with pc:=0}=some final ∧ Halted code final ∧
          ticks ≤ clock n ∧ Result n A delta seedProgram p selected directions initial final directionTicks := by
  exact ⟨program,rfl,program_correct⟩

end NLARootFirstIndividualPencil
end
