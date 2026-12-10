module

public import SpectralRegularisation.Implementation.RootLiteralFirstSelectionReferenceTransportWork

@[expose] public section

/-! Join the exact paired-word statistics to the current normalized inverse
basis. The statistics kernel uses ordinary row-column pairing, without
conjugating W a second time. The pairing value one is derived from W*X=1;
it is never a raw input or a successful-future certificate. -/
noncomputable section
set_option autoImplicit false
namespace NLARootLiteralFirstSelection
open DeterministicSpectralRegularisation NLAMatrixMemoryRefinement
open scoped BigOperators

theorem statistics_values {initial final : MachineState}
    {A : CMatrix (initial.indices 0)} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters}
    (hRef : Reference (initial.indices 0) A delta p initial)
    (hX : initial.indices 15=initial.indices 120002)
    (hW : initial.indices 16=initial.indices 120003)
    (h : NLALocalIterationCandidateStatisticsData.Result initial final) :
    ∀ i : Fin (initial.indices 0),
      NLAPolynomialDegree.readComplex final.memory (final.indices 15) i.val=
        (columnSquare (initial.indices 0) initial i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 16) i.val=
        (rowSquare (initial.indices 0) initial i:ℂ) ∧
      NLAPolynomialDegree.readComplex final.memory (final.indices 17) i.val=1 := by
  intro i
  have hC : NLALocalIterationCandidateStatistics.columnSquare initial i=
      columnSquare (initial.indices 0) initial i := by
    simp only [NLALocalIterationCandidateStatistics.columnSquare,columnSquare,matrix,
      readMatrix,NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,hX]
  have hR : NLALocalIterationCandidateStatistics.rowSquare initial i=
      rowSquare (initial.indices 0) initial i := by
    simp only [NLALocalIterationCandidateStatistics.rowSquare,rowSquare,matrix,
      readMatrix,NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,hW]
  have hP : NLALocalIterationCandidateStatistics.pairing initial i=1 := by
    have hI:=congrArg (fun M : CMatrix (initial.indices 0)=>M i i) hRef.inverse.2
    simpa only [Matrix.mul_apply,Matrix.one_apply_eq,matrix,readMatrix,
      NLAMatrixBlockGather.complexWord,NLAPolynomialDegree.readComplex,hX,hW,
      NLALocalIterationCandidateStatistics.pairing] using hI
  exact ⟨(h.values i).1.trans (congrArg (fun r : ℝ=>(r:ℂ)) hC),
    (h.values i).2.1.trans (congrArg (fun r : ℝ=>(r:ℂ)) hR),
    (h.values i).2.2.1.trans hP⟩

theorem statistics_reference {n : ℕ} {A : CMatrix n} {delta : ℝ}
    {p : NLARootLocalStagePotential.Parameters} {initial final : MachineState}
    (hRef : Reference n A delta p initial)
    (h : NLALocalIterationCandidateStatisticsData.Result initial final) :
    Reference n A delta p final := by
  have hF : initial.indices 31 ≤ final.indices 31 := by
    rw [h.frontier]
    exact (NLALocalIterationCandidateStatisticsGeometry.array_order _ _).1.trans
      ((NLALocalIterationCandidateStatisticsGeometry.array_order _ _).2.1.trans
        ((NLALocalIterationCandidateStatisticsGeometry.array_order _ _).2.2.1.trans
          ((NLALocalIterationCandidateStatisticsGeometry.array_order _ _).2.2.2.1.trans
            (NLALocalIterationCandidateStatisticsGeometry.array_order _ _).2.2.2.2)))
  apply hRef.transfer _ hF (fun a ha=>h.memory a (Or.inl ha))
  intro i hi
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl
  · exact h.dimension
  all_goals exact h.indices _ (by decide) (Or.inr (by decide)) (Or.inr (by decide))

end NLARootLiteralFirstSelection
end
