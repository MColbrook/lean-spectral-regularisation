module

public import SpectralRegularisation.Implementation.RootFirstIndividualPhaseDataWork

@[expose] public section

/-! The computed pencil is transported to the actual current input words.
Its snapshot polynomials are retained,while both adjusted vectors and the
current matrix are identified by the producer's actual prefix frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPhase
open DeterministicSpectralRegularisation

theorem current_matrix {n : ℕ} {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial ticks) :
    NLARootFirstIndividualPencil.B n initial=NLARootFirstIndividualPencil.B n pencilInput :=
  NLARootLiteralFirstSelection.matrix_prefix n 120001 pencilInput initial
    (h.indices 120001 (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
    h.prior.reference.b_span (fun a ha=>h.memory a (Or.inl ha))

theorem current_direction {n : ℕ} {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial ticks) :
    NLARootFirstIndividualPencil.F n initial=NLARootFirstIndividualPencil.F n pencilInput := by
  unfold NLARootFirstIndividualPencil.F
  rw [(h.direction_words 110014 (by decide)).2,(h.direction_words 110015 (by decide)).2]

theorem current_pencil {n : ℕ} {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial ticks)
    (t : ℂ) :
    (NLARootFirstIndividualPencil.B n initial+t • NLARootFirstIndividualPencil.F n initial).charpoly=
      NLARootFirstIndividualPencil.P n pencilInput-Polynomial.C t*NLARootFirstIndividualPencil.Q n pencilInput := by
  rw [current_matrix h,current_direction h]
  exact h.pencil t

theorem direction_spans {n : ℕ} {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial ticks)
    (slot : ℕ) (hs : slot∈[110010,110011,110012,110013,110014,110015]) :
    initial.indices slot+2*n ≤ initial.indices 31 := by
  rw [(h.direction_words slot hs).1]
  exact (NLARootFirstIndividualPencil.penalty_direction_spans h.prior slot hs).trans h.growth

theorem selector_sources {n : ℕ} {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions pencilInput initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPencil.Result n A0 delta seedProgram p selected directions pencilInput initial ticks) :
    NLAIndividualReferenceSelectorFrontData.SourcesBefore initial := by
  obtain ⟨a,b,c⟩:=NLARootFirstIndividualPencil.penalty_selector_sources h.prior
  rw [h.prior.dimension] at a b c
  have hI (i : ℕ) (hi : i∈[114001,114002,114003]) : initial.indices i=pencilInput.indices i :=
    h.indices i (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega)
      (Or.inl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
      (Or.inl (by simp only [List.mem_cons,List.not_mem_nil,or_false] at hi;omega))
  refine ⟨?_,?_,?_⟩
  · rw [hI 114001 (by decide),h.dimension]
    exact a.trans h.growth
  · rw [hI 114002 (by decide),h.dimension]
    exact b.trans h.growth
  · rw [hI 114003 (by decide),h.dimension]
    exact c.trans h.growth

end NLARootFirstIndividualPhase
end
