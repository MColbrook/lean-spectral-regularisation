module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointAdvance
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointData

theorem program_at_advance {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) :
    pointProgram scheme=embedProgram (beforeBlocks scheme 8)
      (NLANaturalIndexCode.program advanceAssignments) (afterBlocks scheme 8)
      (.indexAdd 9507 9507 9512 (address scheme 1)) := by
  rw [program_split scheme 8 (by decide)]
  simp only [embedProgram,block,beforeBlocks_length scheme 8 (by decide)]

theorem advance_cached {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (k m a b output t : ℕ) (s : MachineState) (hc : Cached k m a b output t s) :
    Cached k m a b output (t+1)
      (countedLoopBump (run advanceAssignments s) 9507 9512 (address scheme 1)) := by
  constructor <;>
    simp [advanceAssignments,run,applyAssignment,destination,value,countedLoopBump,
      hc.order,hc.points,hc.temporaryA,hc.temporaryB,hc.counter,hc.leftCursor,
      hc.rightCursor,hc.outputCursor,hc.cells,hc.one,hc.two,hc.zero,hc.outputStride,pointBase]
  all_goals ring

theorem advance_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (k m a b output t : ℕ) (s : MachineState) (hpc : s.pc=address scheme 8)
    (hc : Cached k m a b output t s) :
    ∃ u, execute (pointProgram scheme) 3 s=some u ∧
      (pointProgram scheme)[u.pc]?=some (.indexAdd 9507 9507 9512 (address scheme 1)) ∧
      u.indices 9507=t ∧ u.indices 9501=m ∧ u.indices 9512=1 ∧
      Cached k m a b output (t+1) (countedLoopBump u 9507 9512 (address scheme 1)) ∧
      u.memory=s.memory ∧ u.registers=s.registers ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) := by
  let source : MachineState := {s with pc:=0}
  let v := run advanceAssignments source
  have hStart : relocateState (beforeBlocks scheme 8).length source=s := by
    cases s
    simp_all only [source,relocateState,beforeBlocks_length scheme 8 (by decide),Nat.add_zero]
  obtain ⟨he,hh,hp⟩ := program_correct advanceAssignments source rfl
  have hExec := embedProgram_execute (beforeBlocks scheme 8)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks scheme 8)
    (.indexAdd 9507 9507 9512 (address scheme 1)) advanceAssignments.length source v he
  rw [hStart,←program_at_advance,beforeBlocks_length scheme 8 (by decide)] at hExec
  have hAt := embedProgram_halt_target (beforeBlocks scheme 8)
    (NLANaturalIndexCode.program advanceAssignments) (afterBlocks scheme 8)
    (.indexAdd 9507 9507 9512 (address scheme 1)) v hh
  rw [←program_at_advance,beforeBlocks_length scheme 8 (by decide)] at hAt
  refine ⟨relocateState (address scheme 8) v,by simpa [advanceAssignments] using hExec,hAt,
    ?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [v,source,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.counter
  · simpa [v,source,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.points
  · simpa [v,source,advanceAssignments,run,applyAssignment,relocateState,destination,value] using hc.one
  · rcases hc with ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
    have hLocal : Cached k m a b output t source :=
      ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
    rcases advance_cached scheme k m a b output t source hLocal with
      ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
    exact ⟨hk,hm,hA,hB,ht,ha,hb,ho,hcells,h1,h2,h0,hstride⟩
  · exact run_memory advanceAssignments source
  · exact run_reals advanceAssignments source
  · intro i hi
    change (run advanceAssignments source).indices i=s.indices i
    apply run_index_outside
    simp only [advanceAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl <;> simp only [destination] <;> omega

end NLAPolynomialMatrixPointAdvance
