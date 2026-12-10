module

/- Attributed source port of PolynomialArrayEvaluationAdvanceWork; original pinned source SHA256 8191add89ae67d599bac95d522edc0e6cd9089cd9302c4af47b60548c6d38913. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayEvaluationScalarWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayEvaluationAdvance
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayEvaluationProgram NLAFFTClientPolynomialArrayEvaluationData

theorem advance_cached (k E N m cb ob nb B j : ℕ) (s : MachineState)
    (hc : Cached E N m cb ob nb B j s) :
    Cached E N m cb ob nb B (j+1)
      (countedLoopBump (run advanceAssignments s) 7007 7010 (address k 1)) := by
  constructor <;>
    simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
      hc.entries,hc.coefficients,hc.samples,hc.coefficientCursor,hc.outputCursor,
      hc.nodes,hc.arena,hc.row,hc.zero,hc.one,hc.coefficientStride,hc.outputStride]
  all_goals ring

theorem advance_execute (k E N m cb ob nb B j : ℕ) (s : MachineState)
    (hpc : s.pc=address k 6) (hc : Cached E N m cb ob nb B j s) :
    ∃ t, execute (arrayProgram k) 2 s=some t ∧
      (arrayProgram k)[t.pc]?=some (.indexAdd 7007 7007 7010 (address k 1)) ∧
      t.indices 7007=j ∧ t.indices 7000=E ∧ t.indices 7010=1 ∧
      Cached E N m cb ob nb B (j+1) (countedLoopBump t 7007 7010 (address k 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 7020 ≤ i → t.indices i=s.indices i) := by
  have hstart : s.pc = (beforeBlocks k 6).length := by
    rw [beforeBlocks_length k 6 (by decide)]
    exact hpc
  obtain ⟨he,hAt⟩ := program_in_caller (beforeBlocks k 6) (afterBlocks k 6)
    (.indexAdd 7007 7007 7010 (address k 1)) advanceAssignments s hstart
  rw [←program_at_advance] at he hAt
  refine ⟨run advanceAssignments s,by simpa only [advanceAssignments,List.length_cons,
    List.length_nil] using he,hAt,?_,?_,?_,advance_cached k E N m cb ob nb B j s hc,
    run_memory advanceAssignments s,run_reals advanceAssignments s,?_⟩
  · simpa [advanceAssignments,run,applyAssignment,destination,value] using hc.row
  · simpa [advanceAssignments,run,applyAssignment,destination,value] using hc.entries
  · simpa [advanceAssignments,run,applyAssignment,destination,value] using hc.one
  · intro i hi
    apply run_index_outside
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega

end NLAFFTClientPolynomialArrayEvaluationAdvance
