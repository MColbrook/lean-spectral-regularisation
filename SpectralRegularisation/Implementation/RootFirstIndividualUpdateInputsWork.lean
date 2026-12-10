module

public import SpectralRegularisation.Implementation.RootFirstIndividualUpdateSpectraWork

@[expose] public section

/-! The initial zero proxy, both adjusted vectors, the current matrix and the
selected phase scalar all survive the phase program at their physical addresses. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualUpdate
open Matrix DeterministicSpectralRegularisation NLARootFirstIndividualPhase NLAExternalUniformMatrixBackend
  NLARootLocalStagePotential NLAMatrixMemoryRefinement
variable {backend : UniformBackend} {n ticks arena Ab A j : ℕ}
  {A0 : CMatrix n} {delta : ℝ} {seedProgram : Program} {p : Parameters}
  {selected directions pencilInput initial f : MachineState} {z : ℂ}

theorem phase_inputs
    (h : Result backend n A0 delta seedProgram p selected directions pencilInput initial f ticks arena Ab A j z) :
    f.indices 118000+2*(n*n) ≤ f.indices 31 ∧
      readMatrix f.memory (f.indices 118000) n=0 ∧ f.indices 110014+2*n≤f.indices 31 ∧
      f.indices 110015+2*n≤f.indices 31 ∧ NLARootFirstIndividualPencil.F n f=NLARootFirstIndividualPencil.F n initial ∧
      NLARootFirstIndividualPencil.B n f=NLARootFirstIndividualPencil.B n initial := by
  let hp:=h.prior
  let h0:=h.prior.prior
  have sp0 : pencilInput.indices 118000+2*(n*n) ≤ pencilInput.indices 31 := by
    rw [h0.error_pointer,h0.frontier]
  have a : initial.indices 118000=pencilInput.indices 118000 :=
    hp.indices _ (by decide) (Or.inr (by decide)) (Or.inl (by decide))
  have b : f.indices 118000=initial.indices 118000 :=
    h.indices _ (by decide) (Or.inl (by decide))
  have sp1 : initial.indices 118000+2*(n*n) ≤ initial.indices 31 := by
    rw [a]
    exact sp0.trans hp.growth
  have src : NLARootLiteralFirstSelection.matrix n initial 118000=0 :=
    (NLARootLiteralFirstSelection.matrix_prefix _ _ _ _ a sp0 (fun i hi=>hp.memory i (Or.inl hi))).trans h0.zero_matrix
  have sp (k : ℕ) (hk : k∈[110010,110011,110012,110013,110014,110015]) : f.indices k+2*n≤f.indices 31 := by
    rw [(h.direction_words k hk).1,h.frontier]
    exact direction_spans hp _ hk
  refine ⟨by rw [b,h.frontier];exact sp1,?_,sp _ (by decide),sp _ (by decide),?_,?_⟩
  · exact (NLARootLiteralFirstSelection.matrix_prefix _ _ _ _ b sp1 (fun i hi=>h.memory i (Or.inl hi))).trans src
  · unfold NLARootFirstIndividualPencil.F
    rw [(h.direction_words 110014 (by decide)).2,(h.direction_words 110015 (by decide)).2]
  · exact NLARootLiteralFirstSelection.matrix_prefix _ _ _ _ (h.indices _ (by decide) (Or.inl (by decide)))
      hp.reference.b_span (fun i hi=>h.memory i (Or.inl hi))

end NLARootFirstIndividualUpdate
end
