module

/- Attributed source port of BatchedPolynomialJoinOuterSemanticWork; original pinned source SHA256 960181aa96e0b0011c3b29c43f9c17393b80d2ad22279a5a4aaa40a9dd31a317. Retargets actual multiplication to the proved quotient-FFT backend, preserving the 67*k*P layout with fixed k>=32. Old proof bodies are reused with source attribution; this development file alone supplies no final uniform logarithmic Cauchy rate claim. -/
public import SpectralRegularisation.Implementation.FFTClientBatchedPolynomialJoinInnerSemanticWork
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinOuterLoopWork

@[expose] public section

noncomputable section
namespace NLAFFTClientBatchedPolynomialJoinOuterSemantic
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData
open NLABatchedPolynomialJoinControl NLABatchedPolynomialJoinReady NLABatchedPolynomialJoinBody

structure Invariant (L : Layout) (initial : MachineState) (row : ℕ) (s : MachineState) : Prop extends
    NLABatchedPolynomialJoinOuterLoop.Invariant L initial row s where
  content : NLAFFTClientBatchedPolynomialJoinContent.OuterContent L initial.memory s.memory row

theorem invariant_pc (L : Layout) (initial s : MachineState) (row pc : ℕ)
    (h : Invariant L initial row s) : Invariant L initial row {s with pc:=pc} := by
  exact ⟨NLABatchedPolynomialJoinOuterLoop.invariant_pc L initial s row pc h.toInvariant,h.content⟩

theorem outer_bump_instruction : joinProgram[address 10]?=
    some (.indexAdd 16600 16600 16509 (address 2)) := by
  rw [program_split 10 (by decide),←beforeBlocks_length 10 (by decide)]
  simp [block]

theorem body_execute (L : Layout) (row : ℕ) (initial s : MachineState)
    (hpc : s.pc=address 3) (hInv : Invariant L initial row s) (hr : row<L.rows)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute joinProgram ticks s=some t ∧ ticks ≤ L.cols*(22*L.inputCount+15)+10 ∧
      joinProgram[t.pc]?=some (.indexAdd 16600 16600 16509 (address 2)) ∧
      t.indices 16600=row ∧ t.indices 16500=L.rows ∧ t.indices 16509=1 ∧
      Invariant L initial (row+1) (countedLoopBump t 16600 16509 (address 2)) := by
  obtain ⟨ready,hER,hPR,hCR,hPointers,hRM,hRR,hRI⟩:=row_execute L row s hpc hInv.params hInv.pointers
  have hInner : NLAFFTClientBatchedPolynomialJoinInnerSemantic.Invariant L initial row 0 ready := by
    refine ⟨⟨hCR,hPointers,?_,?_,?_,?_⟩,?_⟩
    · simpa only [NLAToomWeightedAccumulate.inputValue,hRR] using hInv.alpha
    · intro z hz
      exact (congrFun hRM z).trans (hInv.memoryFrame z hz)
    · intro i hi
      exact (hRI i hi).trans (hInv.indexFrame i hi)
    · intro i hi
      exact (congrFun hRR i).trans (hInv.realFrame i hi)
    · have hContent:=NLAFFTClientBatchedPolynomialJoinContent.outer_to_inner L initial.memory s.memory row hInv.content
      simpa only [hRM] using hContent
  obtain ⟨ti,u,hEI,hPU,hTI,hFinal⟩:=NLAFFTClientBatchedPolynomialJoinInnerSemantic.inner_loop_execute
    L row initial ready hPR hInner hr hBefore
  have hKeeps : ∀ a∈shiftAssignments, ¬paramSlot (destination a) := by
    simp [shiftAssignments,destination,paramSlot]
  obtain ⟨t,hES,hPT,hCT,hSM,hSR,hSI⟩:=assignments_execute L shiftAssignments 9 10
    (by decide) rfl hKeeps u hPU hFinal.params
  have hES2 : execute joinProgram 2 u=some t := by simpa [shiftAssignments] using hES
  have he : execute joinProgram (7+ti+2) s=some t := by
    rw [execute_add,execute_add,hER,Option.bind_some,hEI,Option.bind_some]
    exact hES2
  have hCost : L.cols*(22*addCount L row+15) ≤ L.cols*(22*L.inputCount+15) := by
    have hn:=(count_bounds L row).1
    gcongr
  have hcInitial : Params L {u with pc:=0}:=params_transfer L u _ hFinal.params (fun _ _ => rfl)
  have hpInitial : Pointers L row L.cols {u with pc:=0}:=
    ⟨hFinal.pointers.row_eq,hFinal.pointers.col_eq,hFinal.pointers.offset_eq,
      hFinal.pointers.source_eq,hFinal.pointers.destination_eq,hFinal.pointers.count_eq⟩
  let p:=run shiftAssignments {u with pc:=0}
  have hAdvanced:=outer_advanced L row _ hcInitial hpInitial
  have hIndices : (countedLoopBump t 16600 16509 (address 2)).indices=
      (countedLoopBump p 16600 16509 (address 2)).indices := by simp only [countedLoopBump,hSI,p]
  have hpNext : OuterPointers L (row+1) (countedLoopBump t 16600 16509 (address 2)) :=
    ⟨(congrFun hIndices 16600).trans hAdvanced.row_eq,
      (congrFun hIndices 16602).trans hAdvanced.offset_eq,
      (congrFun hIndices 16603).trans hAdvanced.source_eq⟩
  have hCounter : t.indices 16600=row := by
    simp [hSI,shiftAssignments,run,applyAssignment,destination,value,hFinal.pointers.row_eq]
  have hNextContent:=NLAFFTClientBatchedPolynomialJoinContent.inner_to_outer L initial.memory u.memory row hFinal.content
  refine ⟨7+ti+2,t,he,by omega,?_,hCounter,hCT.rows_eq,hCT.one_eq,?_,?_⟩
  · rw [hPT]
    exact outer_bump_instruction
  · refine ⟨params_bump L t hCT 16600 16509 (address 2) (by omega),hpNext,?_,?_,?_,?_⟩
    · simpa only [NLAToomWeightedAccumulate.inputValue,countedLoopBump,hSR] using hFinal.alpha
    · intro z hz
      exact (congrFun hSM z).trans (hFinal.memoryFrame z hz)
    · intro i hi
      have hn : i≠16600 := by omega
      simpa only [countedLoopBump,Function.update_of_ne hn] using
        ((execute_frames _ s _ he).1 i hi).trans (hInv.indexFrame i hi)
    · intro i hi
      exact ((execute_frames _ s _ he).2 i hi).trans (hInv.realFrame i hi)
  · change NLAFFTClientBatchedPolynomialJoinContent.OuterContent L initial.memory t.memory (row+1)
    simpa only [hSM] using hNextContent

theorem outer_loop_execute (L : Layout) (initial s : MachineState)
    (hpc : s.pc=address 2) (hInv : Invariant L initial 0 s)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute joinProgram ticks s=some t ∧ t.pc=address 11 ∧
      ticks ≤ L.rows*(L.cols*(22*L.inputCount+15)+12)+1 ∧ Invariant L initial L.rows t := by
  let Inv:=Invariant L initial
  have hBody : ∀ (row : ℕ) (u : MachineState), row<L.rows → u.pc=address 2 →
      u.indices 16600=row → u.indices 16500=L.rows → u.indices 16509=1 → Inv row u →
      ∃ ticks v, execute joinProgram ticks {u with pc:=address 3}=some v ∧
        ticks ≤ L.cols*(22*L.inputCount+15)+10 ∧
        joinProgram[v.pc]?=some (.indexAdd 16600 16600 16509 (address 2)) ∧
        v.indices 16600=row ∧ v.indices 16500=L.rows ∧ v.indices 16509=1 ∧
        Inv (row+1) (countedLoopBump v 16600 16509 (address 2)) := by
    intro row u hr _ _ _ _ hu
    exact body_execute L row initial {u with pc:=address 3} rfl
      (invariant_pc L initial u row (address 3) hu) hr hBefore
  obtain ⟨ticks,t,he,hpt,hCounter,hCount,hOne,hFinal,ht⟩:=
    countedLoop_execution_at joinProgram 16600 16500 16509 (address 2) (address 3) (address 11)
      L.rows (L.cols*(22*L.inputCount+15)+10) (by decide) (by decide) outer_guard_instruction Inv hBody
      L.rows 0 s (by omega) hpc hInv.pointers.row_eq hInv.params.rows_eq hInv.params.one_eq hInv
  have hInvT : Invariant L initial L.rows t := by
    refine ⟨⟨params_transfer L {t with pc:=address 2} t hFinal.params (fun _ _ => rfl),?_,?_,
      hFinal.memoryFrame,hFinal.indexFrame,hFinal.realFrame⟩,hFinal.content⟩
    · exact ⟨hFinal.pointers.row_eq,hFinal.pointers.offset_eq,hFinal.pointers.source_eq⟩
    · simpa only [NLAToomWeightedAccumulate.inputValue] using hFinal.alpha
  exact ⟨ticks,t,he,hpt,by simpa only [Nat.add_assoc] using ht,hInvT⟩

end NLAFFTClientBatchedPolynomialJoinOuterSemantic

