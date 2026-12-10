module

/- Attributed source port of PolynomialArrayInterpolationControlWork; original pinned source SHA256 474c0f17dd7d2a571ede1a14490a25a656c8fd97a73e158959dde0a9cc49f141. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientPolynomialArrayInterpolationDataWork

@[expose] public section

noncomputable section
namespace NLAFFTClientPolynomialArrayInterpolationControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAFFTClientPolynomialArrayInterpolationProgram NLAFFTClientPolynomialArrayInterpolationData

theorem setup_execute_cached (k E L source output : ℕ) (s : MachineState)
    (hpc : s.pc=address k 0) (hE : s.indices 0=E) (hL : s.indices 1=L)
    (hSource : s.indices 15=source) (hOutput : s.indices 16=output) :
    ∃ t, execute (arrayProgram k) 18 s=some t ∧ t.pc=address k 1 ∧
      Cached E L source output 0 t ∧ t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) := by
  let initial : MachineState := {s with pc:=0}
  let u := run setupAssignments initial
  obtain ⟨he,hh,hp⟩ := program_correct setupAssignments initial rfl
  have hExec := execute_call k 0 1 (NLANaturalIndexCode.program setupAssignments)
    (by decide) rfl s u hpc setupAssignments.length he hh
  refine ⟨callResult k 0 1 u,by simpa [setupAssignments] using hExec,rfl,?_,?_,?_,?_⟩
  · rcases setup_cached E L source output initial hE hL hSource hOutput with
      ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
    exact ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
  · exact run_memory setupAssignments initial
  · exact run_reals setupAssignments initial
  · intro i hi
    change (run setupAssignments initial).indices i=s.indices i
    apply run_index_outside
    simp only [setupAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp only [destination] <;> omega

theorem advance_cached (k E L source output row : ℕ) (s : MachineState)
    (hc : Cached E L source output row s) :
    Cached E L source output (row+1)
      (countedLoopBump (run advanceAssignments s) 9707 9711 (address k 1)) := by
  constructor <;>
    simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
      hc.entries,hc.points,hc.temporaryValues,hc.nodes,hc.arena,hc.counter,
      hc.sourceCursor,hc.outputCursor,hc.zero,hc.one,hc.two,hc.stride]
  all_goals ring

theorem advance_execute (k E L source output row : ℕ) (s : MachineState)
    (hpc : s.pc=address k 8) (hc : Cached E L source output row s) :
    ∃ t, execute (arrayProgram k) 2 s=some t ∧
      (arrayProgram k)[t.pc]?=some (.indexAdd 9707 9707 9711 (address k 1)) ∧
      t.indices 9707=row ∧ t.indices 9700=E ∧ t.indices 9711=1 ∧
      Cached E L source output (row+1) (countedLoopBump t 9707 9711 (address k 1)) ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 9760 ≤ i → t.indices i=s.indices i) := by
  have hstart : s.pc = (beforeBlocks k 8).length := by
    rw [beforeBlocks_length k 8 (by decide)]
    exact hpc
  obtain ⟨he,hAt⟩ := program_in_caller (beforeBlocks k 8) (afterBlocks k 8)
    (.indexAdd 9707 9707 9711 (address k 1)) advanceAssignments s hstart
  rw [←program_at_advance] at he hAt
  refine ⟨run advanceAssignments s,by simpa only [advanceAssignments,List.length_cons,
    List.length_nil] using he,hAt,?_,?_,?_,advance_cached k E L source output row s hc,
    run_memory advanceAssignments s,run_reals advanceAssignments s,?_⟩
  · simpa [advanceAssignments,run,applyAssignment,destination,value] using hc.counter
  · simpa [advanceAssignments,run,applyAssignment,destination,value] using hc.entries
  · simpa [advanceAssignments,run,applyAssignment,destination,value] using hc.one
  · intro i hi
    apply run_index_outside
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega

end NLAFFTClientPolynomialArrayInterpolationControl
