module

public import SpectralRegularisation.Implementation.PolynomialArrayInterpolationDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialArrayInterpolationControl
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialArrayInterpolationProgram NLAPolynomialArrayInterpolationData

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
  let initial : MachineState := {s with pc:=0}
  let u := run advanceAssignments initial
  have hStart : relocateState (beforeBlocks k 8).length initial=s := by
    cases s
    simp_all only [initial,relocateState,beforeBlocks_length k 8 (by decide),Nat.add_zero]
  obtain ⟨he,hh,hp⟩ := program_correct advanceAssignments initial rfl
  have hExec := embedProgram_execute (beforeBlocks k 8)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 8)
    (.indexAdd 9707 9707 9711 (address k 1)) advanceAssignments.length initial u he
  rw [hStart,←program_at_advance,beforeBlocks_length k 8 (by decide)] at hExec
  have hAt := embedProgram_halt_target (beforeBlocks k 8)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks k 8)
    (.indexAdd 9707 9707 9711 (address k 1)) u hh
  rw [←program_at_advance,beforeBlocks_length k 8 (by decide)] at hAt
  refine ⟨relocateState (address k 8) u,by simpa [advanceAssignments] using hExec,hAt,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [u,initial,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.counter
  · simpa [u,initial,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.entries
  · simpa [u,initial,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.one
  · rcases hc with ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
    have hLocal : Cached E L source output row initial :=
      ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
    rcases advance_cached k E L source output row initial hLocal with
      ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
    exact ⟨hE,hL,hTmp,hNode,hArena,hRow,hSource,hOutput,h0,h1,h2,hStride⟩
  · exact run_memory advanceAssignments initial
  · exact run_reals advanceAssignments initial
  · intro i hi
    change (run advanceAssignments initial).indices i=s.indices i
    apply run_index_outside
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl <;> simp only [destination] <;> omega

end NLAPolynomialArrayInterpolationControl
