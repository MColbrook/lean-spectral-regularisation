module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsPrefixWork

@[expose] public section

/-! Actual publication restores the original dimension, width, precision
and live low metadata and returns the exact paired statistics tables.
The source X/Y pointers and transpose pointer are retained explicitly. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatisticsReturn
open DeterministicSpectralRegularisation NLAPolynomialDegree NLANaturalIndexCode
open NLALocalIterationCandidateStatisticsProgram NLALocalIterationCandidateStatisticsData
open NLALocalIterationCandidateStatisticsCache NLALocalIterationCandidateStatisticsWordFrames

theorem return_correct (initial t : MachineState) (hpc : t.pc=address 5)
    (hc : Cache initial (initial.indices 0) t) (hp : Prefix initial (initial.indices 0) t) :
    ∃ final,execute statisticsProgram 25 t=some final ∧ Halted statisticsProgram final ∧
      final.pc=address 6 ∧ Result initial final := by
  let final:=prepared 5 6 returnAssignments t
  have he:=setup_execution 5 6 returnAssignments (by decide) rfl t hpc
  change execute statisticsProgram 25 t=some final at he
  obtain ⟨hN,hW,hA,hB,hP,hE⟩:=return_values hc
  change final.indices 31=finalEnd (initial.indices 0) (initial.indices 31) at hE
  have hM : final.memory=t.memory:=prepared_memory _ _ _ _
  have hR : final.registers=t.registers:=prepared_registers _ _ _ _
  have hHigh (i : ℕ) (hi : 47200 ≤ i) : final.indices i=t.indices i := by
    apply prepared_index
    simp [returnAssignments,destination]
    omega
  refine ⟨final,he,root_halted final rfl,rfl,hN,hW,return_bits hc,
    (hHigh _ (by decide)).trans hc.X,(hHigh _ (by decide)).trans hc.Y,
    (hHigh _ (by decide)).trans hc.transpose,hA,hB,hP,hE,?_,?_,return_metadata hc,?_,?_,?_⟩
  · intro i
    rw [hA,hB,hP,hM]
    exact ⟨hp.alpha i i.isLt,hp.beta i i.isLt,hp.pairing i i.isLt,
      columnSquare_nonnegative initial i,rowSquare_nonnegative initial i⟩
  · intro i j
    rw [(hHigh _ (by decide)).trans hc.transpose,hM]
    exact hp.transpose i j
  · intro i hi hs hPrivate
    exact (hHigh i hi).trans (hp.indices i hi hs hPrivate)
  · intro i hi
    exact (congrFun hR i).trans (hp.registers i hi)
  · intro a ha
    rw [hM]
    rw [hE] at ha
    exact hp.memory a ha

end NLALocalIterationCandidateStatisticsReturn
end
