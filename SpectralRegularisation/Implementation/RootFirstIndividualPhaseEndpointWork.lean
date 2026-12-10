module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseExecutionWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseTransferWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseChoiceWork
public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseClockWork

@[expose] public section

/-! The approved first-phase endpoint derives every raw guard from the
actual produced pencil Result. Phase scratch is dead after publication.
No updated physical matrix or old-pole disjointness is claimed here. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation NLAExternalUniformMatrixBackend

theorem Result.output_pc {backend : UniformBackend} {n F Ab A j ticks : ℕ}
    {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial final : MachineState} {z : ℂ}
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial final ticks F Ab A j z) (pc : ℕ) :
    Result backend n A0 delta seedProgram p selected directions pencilInput initial {final with pc:=pc} ticks F Ab A j z := by
  rcases h with ⟨hPrior,hD,hR,hL,hBits,hFront,hRef,hMean,hParam,hJ,hAb,hBudget,hDyadic,
    hArena,hScalar,hPhase,hC,hAvoid,hDirs,hMeta,hI,hReal,hMem⟩
  refine ⟨hPrior,hD,hR,hL,hBits,hFront,?_,?_,?_,hJ,hAb,hBudget,hDyadic,hArena,hScalar,
    hPhase,hC,hAvoid,hDirs,hMeta,hI,hReal,hMem⟩
  · exact hRef.transfer (fun _ _=>rfl) le_rfl (fun _ _=>rfl)
  · exact {hMean with}
  · exact {hParam with}

theorem program_correct (backend : UniformBackend)
    (n : ℕ) (A0 : CMatrix n) (delta : ℝ) (seedProgram : Program)
    (p : NLARootLocalStagePotential.Parameters) (selected directions pencilInput initial : MachineState) (directionTicks : ℕ)
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks) :
    ∃ (ticks F Ab A j : ℕ) (final : MachineState) (z : ℂ),
      execute (program backend) ticks {initial with pc:=0}=some final ∧ Halted (program backend) final ∧
      (ticks:ℝ) ≤ clock backend n Ab A ∧
      Result backend n A0 delta seedProgram p selected directions pencilInput initial final directionTicks F Ab A j z := by
  obtain ⟨t,tk,F,Ab,A,j,kernel,z,he,hh,ht,hk⟩:=actual_execution backend n A0 delta seedProgram p
    selected directions pencilInput initial directionTicks h
  obtain ⟨h0,h1,h2,hBits,hJ,hAb⟩:=returned_values h.dimension hk
  have hScalarEq :
      (⟨(returned kernel).registers 127040,(returned kernel).registers 127041⟩:ℂ)=
        (⟨kernel.registers 4,kernel.registers 5⟩:ℂ) :=
    (returned_scalar hk).trans hk.scalar.symm
  have hResult : Result backend n A0 delta seedProgram p selected directions pencilInput initial
      (returned kernel) directionTicks F Ab A j z := by
    refine {
      prior:=h
      dimension:=h0
      right_rank:=h1
      left_rank:=h2
      bits:=hBits
      frontier:=returned_metadata hk 31 (by decide) (by decide)
      reference:=returned_reference h hk
      meanings:=returned_meanings h hk
      parameters:=returned_parameters h hk
      selected_index:=⟨hJ,hk.selected_index.2⟩
      budget_word:=hAb
      budgets:=hk.budgets
      dyadic:=hk.dyadic
      arena:=hk.arena
      scalar:=returned_scalar hk
      phase:=phase_choice h hk
      coefficient:=(returned_coefficient hk).trans h.coefficient_zero
      node_avoidance:=?_
      direction_words:=returned_direction_words h hk
      metadata:=returned_metadata hk
      indices:=returned_indices hk
      reals:=returned_reals hk
      memory:=returned_memory hk }
    intro i
    have hAvoid:=hk.node_avoidance i.val i.isLt
    rw [←hScalarEq] at hAvoid
    exact hAvoid
  exact ⟨t,F,Ab,A,j,{returned kernel with pc:=size backend},z,he,hh,ht,hResult.output_pc (size backend)⟩

theorem exists_fixed_first_individual_phase :
    ∃ (backend : UniformBackend) (code : Program) (C : ℝ),code=program backend ∧ 0 < C ∧
      ∀ (n : ℕ) (A0 : CMatrix n) (delta : ℝ) (seedProgram : Program)
        (p : NLARootLocalStagePotential.Parameters) (selected directions pencilInput initial : MachineState) (directionTicks : ℕ),
      NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial directionTicks →
        ∃ (ticks F Ab A j : ℕ) (final : MachineState) (z : ℂ),
          execute code ticks {initial with pc:=0}=some final ∧ Halted code final ∧
          (ticks:ℝ) ≤ clock backend n Ab A ∧
          (ticks:ℝ) ≤ C*(n+1:ℝ)^2*((Nat.clog 2 (n+1):ℝ)+2)^4 ∧
          Result backend n A0 delta seedProgram p selected directions pencilInput initial final directionTicks F Ab A j z := by
  obtain ⟨backend,_hGap⟩:=NLABrentKungTraceBackend.exists_backend_with_rank_gap
  obtain ⟨C,hC,hBound⟩:=clock_bound backend
  refine ⟨backend,program backend,C,rfl,hC,?_⟩
  intro n A0 delta seedProgram p selected directions pencilInput initial directionTicks h
  obtain ⟨t,F,Ab,A,j,final,z,he,hh,ht,hr⟩:=program_correct backend n A0 delta seedProgram p
    selected directions pencilInput initial directionTicks h
  have hn : 2 ≤ n := h.parameters.1 ▸ p.order
  exact ⟨t,F,Ab,A,j,final,z,he,hh,ht,
    ht.trans (hBound n Ab A hn hr.budgets.1 hr.budgets.2.1 hr.budgets.2.2),hr⟩

end NLARootFirstIndividualPhase
end
