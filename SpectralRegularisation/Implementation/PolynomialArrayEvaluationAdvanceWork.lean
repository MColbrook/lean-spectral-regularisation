module

public import SpectralRegularisation.Implementation.PolynomialArrayEvaluationScalarWork

@[expose] public section

noncomputable section
namespace NLAPolynomialArrayEvaluationAdvance
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialArrayEvaluationProgram NLAPolynomialArrayEvaluationData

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
  let source : MachineState := {s with pc:=0}
  let u := run advanceAssignments source
  have hStart : relocateState (beforeBlocks k 6).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length k 6 (by decide),Nat.add_zero]
  obtain ⟨he,hh,hp⟩ := program_correct advanceAssignments source rfl
  have hExec := embedProgram_execute (beforeBlocks k 6)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 6)
    (.indexAdd 7007 7007 7010 (address k 1)) advanceAssignments.length source u he
  rw [hStart,←program_at_advance,beforeBlocks_length k 6 (by decide)] at hExec
  have hAt := embedProgram_halt_target (beforeBlocks k 6)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 6)
    (.indexAdd 7007 7007 7010 (address k 1)) u hh
  rw [←program_at_advance,beforeBlocks_length k 6 (by decide)] at hAt
  refine ⟨relocateState (address k 6) u,by simpa [advanceAssignments] using hExec,hAt,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [u,source,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.row
  · simpa [u,source,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.entries
  · simpa [u,source,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.one
  · rcases hc with ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
    have hLocal : Cached E N m cb ob nb B j source :=
      ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
    rcases advance_cached k E N m cb ob nb B j source hLocal with
      ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
    exact ⟨he,hn,hm,hc,ho,hnb,hb,hj,hz,h1,hcn,hom⟩
  · exact run_memory advanceAssignments source
  · exact run_reals advanceAssignments source
  · intro i hi
    change (run advanceAssignments source).indices i=s.indices i
    apply run_index_outside
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega

end NLAPolynomialArrayEvaluationAdvance
