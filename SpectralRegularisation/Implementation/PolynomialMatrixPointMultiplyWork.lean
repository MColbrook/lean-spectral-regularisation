module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointMultiply
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointData

theorem matrix_ready (k m a b output t : ℕ) (s : MachineState)
    (hc : Cached k m a b output t s) :
    let u := run matrixAssignments {s with pc:=0}
    u.indices 1004=k ∧ u.indices 1005=temporaryA output k m ∧
      u.indices 1006=temporaryB output k m ∧ u.indices 1007=pointBase output k t := by
  simp [matrixAssignments,run,applyAssignment,destination,value,
    hc.order,hc.temporaryA,hc.temporaryB,hc.outputCursor,hc.zero]

theorem matrix_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) (hq : 2 ≤ q)
    (k m a b output t : ℕ) (s : MachineState) (hpc : s.pc=address scheme 6)
    (hc : Cached k m a b output t s) (ht : t<m) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧ u.pc=address scheme 8 ∧
      ticks ≤ NLAUniformMatrixRoot.rootClock q R k+6 ∧ Cached k m a b output t u ∧
      NLAMatrixMemoryRefinement.readMatrix u.memory (pointBase output k t) k=
        NLAMatrixMemoryRefinement.readMatrix s.memory (temporaryA output k m) k*
          NLAMatrixMemoryRefinement.readMatrix s.memory (temporaryB output k m) k ∧
      (∀ z, (z<pointBase output k t ∨ pointBase output k t+2*k*k ≤ z) →
        (z<arena output k m ∨ endAddress q R output k m ≤ z) → u.memory z=s.memory z) ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  let v := run matrixAssignments {s with pc:=0}
  let ready := callResult scheme 7 v
  obtain ⟨he,hh,hp⟩ := program_correct matrixAssignments {s with pc:=0} rfl
  have hSetup := execute_call scheme 6 7 (NLANaturalIndexCode.program matrixAssignments)
    (by decide) rfl s v hpc matrixAssignments.length he hh
  obtain ⟨hK,hA,hB,hOutput⟩ := matrix_ready k m a b output t s hc
  have hReadyMem : ready.memory=s.memory := run_memory matrixAssignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals matrixAssignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 9500 ≤ i) : ready.indices i=s.indices i := by
    change (run matrixAssignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    simp only [matrixAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro e he
    rcases he with rfl|rfl|rfl|rfl <;> simp only [destination] <;> omega
  obtain ⟨tm,final,hem,hhm,hpm,htm,hProduct,hMem,hIdx,hReals⟩ :=
    NLAUniformMatrixRoot.rootProgram_correct scheme hq k (temporaryA output k m)
      (temporaryB output k m) (pointBase output k t) {ready with pc:=0}
      rfl hK hA hB hOutput
  have hClock : tm ≤ NLAUniformMatrixRoot.rootClock q R k := by
    simpa only [NLAUniformMatrixRoot.rootClock] using htm
  change (∀ z, (z<pointBase output k t ∨ pointBase output k t+2*k*k ≤ z) →
    (z<NLAMatrixRootSetup.rawEnd k (temporaryA output k m) (temporaryB output k m) (pointBase output k t) ∨
      NLAUniformMatrixRoot.workspaceEnd q R k (temporaryA output k m) (temporaryB output k m) (pointBase output k t) ≤ z) →
    final.memory z=ready.memory z) at hMem
  rw [rawEnd_eq_arena output k m t ht,workspaceEnd_eq_endAddress q R output k m t ht] at hMem
  have hCall := execute_call scheme 7 8 (NLAUniformMatrixRoot.rootProgram scheme)
    (by decide) rfl ready final rfl tm hem hhm
  have hExec : execute (pointProgram scheme) (matrixAssignments.length+1+(tm+1)) s=
      some (callResult scheme 8 final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨matrixAssignments.length+1+(tm+1),callResult scheme 8 final,hExec,rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [matrixAssignments,List.length_cons,List.length_nil]
    omega
  · apply cached_transfer k m a b output t s _ hc
    intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · simpa only [callResult,hReadyMem] using hProduct
  · intro z hz hza
    exact (hMem z hz hza).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i (by omega))
  · intro i hi
    exact (hReals i (by omega)).trans (congrFun hReadyReals i)

end NLAPolynomialMatrixPointMultiply
