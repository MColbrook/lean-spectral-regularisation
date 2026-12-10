module

public import SpectralRegularisation.Implementation.LocalIterationCandidateStatisticsExecutionWork

@[expose] public section

/-! Literal approved raw statistics interface, realized by the actual
fixed program and its exact paired-word execution. This supplies no
inverse, nonzero pairing, selected vectors or successful future trace. -/
noncomputable section
set_option autoImplicit false
namespace NLALocalIterationCandidateStatistics
open DeterministicSpectralRegularisation NLAPolynomialDegree

theorem exists_fixed_statistics : ∃ (program : Program) (C : ℕ),0<C ∧
    ∀ initial : MachineState,initial.pc=0 →
      initial.indices 15+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      initial.indices 16+2*(initial.indices 0*initial.indices 0) ≤ initial.indices 31 →
      ∃ ticks final,execute program ticks initial=some final ∧ Halted program final ∧
        ticks ≤ C*(initial.indices 0+1)^2 ∧
        final.indices 0=initial.indices 0 ∧ final.indices 1=initial.indices 1 ∧
        final.indices 4500=initial.indices 4500 ∧
        final.indices 113610=initial.indices 15 ∧ final.indices 113611=initial.indices 16 ∧
        final.indices 113612=initial.indices 31+2*initial.indices 0 ∧
        final.indices 15=initial.indices 31+2*(initial.indices 0*initial.indices 0)+2*initial.indices 0 ∧
        final.indices 16=final.indices 15+2*initial.indices 0 ∧
        final.indices 17=final.indices 16+2*initial.indices 0 ∧
        final.indices 31=initial.indices 31+2*(initial.indices 0*initial.indices 0)+8*initial.indices 0 ∧
        (∀ i : Fin (initial.indices 0),
          readComplex final.memory (final.indices 15) i.val=(columnSquare initial i:ℂ) ∧
          readComplex final.memory (final.indices 16) i.val=(rowSquare initial i:ℂ) ∧
          readComplex final.memory (final.indices 17) i.val=pairing initial i ∧
          0 ≤ columnSquare initial i ∧ 0 ≤ rowSquare initial i) ∧
        (∀ i j : Fin (initial.indices 0),
          readComplex final.memory (final.indices 113612) (initial.indices 0*i.val+j.val)=
            readComplex initial.memory (initial.indices 15) (initial.indices 0*j.val+i.val)) ∧
        (∀ i,18 ≤ i → i ≤ 35 → i≠31 → final.indices i=initial.indices i) ∧
        (∀ i,47200 ≤ i → (i<59000 ∨ 59106 ≤ i) → (i<113600 ∨ 113700 ≤ i) →
          final.indices i=initial.indices i) ∧
        (∀ i,67 ≤ i → final.registers i=initial.registers i) ∧
        (∀ address,address < initial.indices 31 ∨ final.indices 31 ≤ address →
          final.memory address=initial.memory address) := by
  refine ⟨NLALocalIterationCandidateStatisticsProgram.statisticsProgram,1000,by decide,?_⟩
  intro initial hp hX hY
  obtain ⟨ticks,final,he,hh,_,ht,h⟩:=
    NLALocalIterationCandidateStatisticsExecution.statisticsProgram_correct initial hp hX hY
  refine ⟨ticks,final,he,hh,ht.trans (NLALocalIterationCandidateStatisticsGeometry.clock_quadratic _),
    h.dimension,h.width,h.bits,h.X_pointer,h.Y_pointer,?_,?_,?_,?_,?_,
    h.values,h.transpose,h.metadata,h.indices,h.registers,h.memory⟩
  · exact h.transpose_pointer
  · rw [h.alpha_pointer]
    unfold NLALocalIterationCandidateStatisticsData.alphaBase NLALocalIterationCandidateStatisticsData.transposeBase
    ring
  · rw [h.beta_pointer,h.alpha_pointer]
    rfl
  · rw [h.pairing_pointer,h.beta_pointer]
    rfl
  · rw [h.frontier]
    exact (NLALocalIterationCandidateStatisticsGeometry.layout _ _).2.2.2.2.2

end NLALocalIterationCandidateStatistics
end
