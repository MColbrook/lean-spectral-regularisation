module

public import SpectralRegularisation.Implementation.PolynomialMatrixPointDataWork

@[expose] public section

noncomputable section
namespace NLAPolynomialMatrixPointGather
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLAPolynomialMatrixPointProgram NLAPolynomialMatrixPointLayout NLAPolynomialMatrixPointData

theorem gather_stage {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (b first next count source destination stride : ℕ) (assignments : List Assignment)
    (hb : b<10) (hFirst : first<10)
    (hSetupBlock : block scheme b=call scheme b first (NLANaturalIndexCode.program assignments))
    (hGatherBlock : block scheme first=call scheme first next NLAToomStridedGather.gatherProgram)
    (hBound : ∀ a ∈ assignments, NLANaturalIndexCode.destination a<9500)
    (s : MachineState) (hpc : s.pc=address scheme b)
    (hCount : (run assignments {s with pc:=0}).indices 0=count)
    (hSource : (run assignments {s with pc:=0}).indices 16=source)
    (hDestination : (run assignments {s with pc:=0}).indices 17=destination)
    (hStride : (run assignments {s with pc:=0}).indices 20=stride)
    (hPositive : 1 ≤ stride)
    (hSeparate : destination+2*count ≤ source ∨ source+2*stride*count ≤ destination) :
    ∃ ticks t, execute (pointProgram scheme) ticks s=some t ∧ t.pc=address scheme next ∧
      ticks ≤ assignments.length+11*count+10 ∧
      (∀ i < count, NLAToomStridedGather.complexWord t.memory destination i=
        NLAToomStridedGather.complexWord s.memory source (stride*i)) ∧
      (∀ z, z<destination ∨ destination+2*count ≤ z → t.memory z=s.memory z) ∧
      (∀ i, 9500 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  let u := run assignments {s with pc:=0}
  let ready := callResult scheme first u
  obtain ⟨he,hh,hp⟩ := program_correct assignments {s with pc:=0} rfl
  have hSetup := execute_call scheme b first (NLANaturalIndexCode.program assignments)
    hb hSetupBlock s u hpc assignments.length he hh
  have hReadyMem : ready.memory=s.memory := run_memory assignments {s with pc:=0}
  have hReadyReals : ready.registers=s.registers := run_reals assignments {s with pc:=0}
  have hReadyHigh (i : ℕ) (hi : 9500 ≤ i) : ready.indices i=s.indices i := by
    change (run assignments {s with pc:=0}).indices i=s.indices i
    apply run_index_outside
    intro a ha
    have h := hBound a ha
    omega
  obtain ⟨tg,final,heg,hhg,hpg,hWords,hOutside,hCountFinal,hIdx,hReals,htg⟩ :=
    NLAToomStridedGather.gatherProgram_correct count source destination stride {ready with pc:=0}
      rfl hCount hSource hDestination hStride hPositive hSeparate
  have hCall := execute_call scheme first next NLAToomStridedGather.gatherProgram
    hFirst hGatherBlock ready final rfl tg heg hhg
  have hExec : execute (pointProgram scheme) (assignments.length+1+(tg+1)) s=
      some (callResult scheme next final) := by
    rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  refine ⟨assignments.length+1+(tg+1),callResult scheme next final,hExec,rfl,by omega,?_,?_,?_,?_⟩
  · intro i hi
    simpa only [callResult,hReadyMem] using hWords i hi
  · intro z hz
    exact (hOutside z hz).trans (congrFun hReadyMem z)
  · intro i hi
    exact (hIdx i (by omega)).trans (hReadyHigh i hi)
  · intro i hi
    exact (hReals i (by omega)).trans (congrFun hReadyReals i)

theorem gatherA_ready (k m a b output t : ℕ) (s : MachineState)
    (hc : Cached k m a b output t s) :
    let u := run gatherAAssignments {s with pc:=0}
    u.indices 0=k*k ∧ u.indices 16=a+2*t ∧
      u.indices 17=temporaryA output k m ∧ u.indices 20=m := by
  simp [gatherAAssignments,run,applyAssignment,destination,value,
    hc.cells,hc.leftCursor,hc.temporaryA,hc.points,hc.zero]

theorem gatherB_ready (k m a b output t : ℕ) (s : MachineState)
    (hc : Cached k m a b output t s) :
    let u := run gatherBAssignments {s with pc:=0}
    u.indices 0=k*k ∧ u.indices 16=b+2*t ∧
      u.indices 17=temporaryB output k m ∧ u.indices 20=m := by
  simp [gatherBAssignments,run,applyAssignment,destination,value,
    hc.cells,hc.rightCursor,hc.temporaryB,hc.points,hc.zero]

theorem gatherA_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (k m a b output t : ℕ) (s : MachineState) (hpc : s.pc=address scheme 2)
    (hc : Cached k m a b output t s) (ht : t<m) (hBefore : valuesEnd a k m ≤ output) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧ u.pc=address scheme 4 ∧
      ticks ≤ 11*(k*k)+14 ∧ Cached k m a b output t u ∧
      NLAMatrixMemoryRefinement.readMatrix u.memory (temporaryA output k m) k=pointMatrix s.memory a k m t ∧
      (∀ z, z<temporaryA output k m ∨ temporaryA output k m+2*(k*k) ≤ z → u.memory z=s.memory z) ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  obtain ⟨hCount,hSource,hDestination,hStride⟩ := gatherA_ready k m a b output t s hc
  have hBound : ∀ a ∈ gatherAAssignments, destination a<9500 := by
    simp only [gatherAAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [destination]
  obtain ⟨ticks,u,he,hpc,hticks,hWords,hMem,hIdx,hReals⟩ :=
    gather_stage scheme 2 3 4 (k*k) (a+2*t) (temporaryA output k m) m gatherAAssignments
      (by decide) (by decide) rfl rfl hBound s hpc hCount hSource hDestination hStride (by omega)
      (Or.inr (gather_before_temporaryA a output k m t hBefore ht))
  refine ⟨ticks,u,he,hpc,?_,
    cached_transfer k m a b output t s u hc hIdx,gathered_matrix s.memory u.memory a _ k m t hWords,hMem,?_,hReals⟩
  · simp only [gatherAAssignments,List.length_cons,List.length_nil] at hticks
    omega
  · intro i hi
    exact hIdx i (by omega)

theorem gatherB_execute {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R)
    (k m a b output t : ℕ) (s : MachineState) (hpc : s.pc=address scheme 4)
    (hc : Cached k m a b output t s) (ht : t<m) (hBefore : valuesEnd b k m ≤ output) :
    ∃ ticks u, execute (pointProgram scheme) ticks s=some u ∧ u.pc=address scheme 6 ∧
      ticks ≤ 11*(k*k)+14 ∧ Cached k m a b output t u ∧
      NLAMatrixMemoryRefinement.readMatrix u.memory (temporaryB output k m) k=pointMatrix s.memory b k m t ∧
      (∀ z, z<temporaryB output k m ∨ temporaryB output k m+2*(k*k) ≤ z → u.memory z=s.memory z) ∧
      (∀ i, 9540 ≤ i → u.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → u.registers i=s.registers i) := by
  obtain ⟨hCount,hSource,hDestination,hStride⟩ := gatherB_ready k m a b output t s hc
  have hBound : ∀ a ∈ gatherBAssignments, destination a<9500 := by
    simp only [gatherBAssignments,List.mem_cons,List.not_mem_nil,or_false]
    intro a ha
    rcases ha with rfl|rfl|rfl|rfl <;> simp [destination]
  obtain ⟨ticks,u,he,hpc,hticks,hWords,hMem,hIdx,hReals⟩ :=
    gather_stage scheme 4 5 6 (k*k) (b+2*t) (temporaryB output k m) m gatherBAssignments
      (by decide) (by decide) rfl rfl hBound s hpc hCount hSource hDestination hStride (by omega)
      (Or.inr (gather_before_temporaryB b output k m t hBefore ht))
  refine ⟨ticks,u,he,hpc,?_,
    cached_transfer k m a b output t s u hc hIdx,gathered_matrix s.memory u.memory b _ k m t hWords,hMem,?_,hReals⟩
  · simp only [gatherBAssignments,List.length_cons,List.length_nil] at hticks
    omega
  · intro i hi
    exact hIdx i (by omega)

end NLAPolynomialMatrixPointGather
