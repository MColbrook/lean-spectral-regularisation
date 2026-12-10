module

public import SpectralRegularisation.Implementation.RootFirstIndividualPencilSimilarityWork

@[expose] public section

/-! Every coordinate identity and nonzero condition is recovered from the
already executed direction certificate and the actual penalty frames. -/
noncomputable section
set_option autoImplicit false
namespace NLARootFirstIndividualPencil
open DeterministicSpectralRegularisation

theorem penalty_direction_spans {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks)
    (slot : ℕ) (hs : slot∈[110010,110011,110012,110013,110014,110015]) :
    initial.indices slot+2*n ≤ initial.indices 31 := by
  obtain ⟨_,_,_,k,_,hSpans,_,_,_,_⟩:=NLARootFirstIndividualCall.called_certificate
    n A delta seedProgram p selected directions ticks h.direction h.called
  rw [(h.direction_words slot hs).1,h.frontier]
  exact (hSpans slot hs).2.trans (Nat.le_add_right _ _)

theorem penalty_coordinate_meaning {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks) :
    NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110012)=
      (NLARootLiteralFirstSelection.matrix n initial 120003).mulVec
        (NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110014)) ∧
    NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110013)=
      Matrix.vecMul (NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110015))
        (NLARootLiteralFirstSelection.matrix n initial 120002) := by
  obtain ⟨_,_,_,k,_,_,hLeft,hRight,_,_⟩:=NLARootFirstIndividualCall.called_certificate
    n A delta seedProgram p selected directions ticks h.direction h.called
  have hX : NLARootLiteralFirstSelection.matrix n initial 120002=
      NLARootLiteralFirstSelection.matrix n directions 120002 :=
    NLARootLiteralFirstSelection.matrix_prefix n 120002 directions initial
      (h.high_indices 120002 (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
      h.direction.reference.x_span (fun a ha=>h.memory a (Or.inl ha))
  have hW : NLARootLiteralFirstSelection.matrix n initial 120003=
      NLARootLiteralFirstSelection.matrix n directions 120003 :=
    NLARootLiteralFirstSelection.matrix_prefix n 120003 directions initial
      (h.high_indices 120003 (by decide) (Or.inr (by decide)) (Or.inl (by decide)))
      h.direction.reference.w_span (fun a ha=>h.memory a (Or.inl ha))
  constructor
  · rw [(h.direction_words 110012 (by decide)).2,hW,
      (h.direction_words 110014 (by decide)).2]
    exact hLeft
  · rw [(h.direction_words 110013 (by decide)).2,hX,
      (h.direction_words 110015 (by decide)).2]
    exact hRight

theorem penalty_coordinate_nonzero {n : ℕ} {A : CMatrix n} {delta : ℝ} {seedProgram : Program}
    {p : NLARootLocalStagePotential.Parameters} {selected directions initial : MachineState} {ticks : ℕ}
    (h : NLARootFirstIndividualPenalty.Result n A delta seedProgram p selected directions initial ticks) :
    ∀ i : Fin n,
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 110012) i.val≠0 ∧
      NLAPolynomialDegree.readComplex initial.memory (initial.indices 110013) i.val≠0 := by
  obtain ⟨_,_,_,k,hCert,_,hLeft,hRight,_,_⟩:=NLARootFirstIndividualCall.called_certificate
    n A delta seedProgram p selected directions ticks h.direction h.called
  intro i
  have hl : NLAIndividualMatrixVector.readVector n directions.memory (directions.indices 110012) i≠0 := by
    rw [hLeft]
    exact (hCert.reference_nonzero i).1
  have hr : NLAIndividualMatrixVector.readVector n directions.memory (directions.indices 110013) i≠0 := by
    rw [hRight]
    exact (hCert.reference_nonzero i).2
  constructor
  · change NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110012) i≠0
    rw [(h.direction_words 110012 (by decide)).2]
    exact hl
  · change NLAIndividualMatrixVector.readVector n initial.memory (initial.indices 110013) i≠0
    rw [(h.direction_words 110013 (by decide)).2]
    exact hr

end NLARootFirstIndividualPencil
end
