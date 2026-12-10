module

public import SpectralRegularisation.Implementation.BatchedPolynomialJoinAddWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialJoinBody
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData
open NLABatchedPolynomialJoinControl NLABatchedPolynomialJoinReady NLABatchedPolynomialJoinAdd

theorem row_execute (L : Layout) (row : ℕ) (s : MachineState)
    (hpc : s.pc=address 3) (hc : Params L s) (hp : OuterPointers L row s) :
    ∃ t, execute joinProgram 7 s=some t ∧ t.pc=address 4 ∧ Params L t ∧ Pointers L row 0 t ∧
      t.memory=s.memory ∧ t.registers=s.registers ∧
      (∀ i, 16700 ≤ i → t.indices i=s.indices i) := by
  have hKeeps : ∀ a∈rowAssignments, ¬paramSlot (destination a) := by
    simp [rowAssignments,destination,paramSlot]
  obtain ⟨t,he,hpt,hct,hm,hr,hidx⟩:=assignments_execute L rowAssignments 3 4 (by decide) rfl hKeeps s hpc hc
  have he7 : execute joinProgram 7 s=some t := by simpa [rowAssignments] using he
  have hcInitial : Params L {s with pc:=0}:=params_transfer L s _ hc (fun _ _ => rfl)
  have hpInitial : OuterPointers L row {s with pc:=0}:=⟨hp.row_eq,hp.offset_eq,hp.source_eq⟩
  have hPointers:=pointers_transfer L row 0 (run rowAssignments {s with pc:=0}) t
    (row_ready L row _ hcInitial hpInitial) (fun i _ => congrFun hidx i)
  exact ⟨t,he7,hpt,hct,hPointers,hm,hr,(execute_frames _ s _ he7).1⟩

theorem inner_guard_instruction : joinProgram[address 4]?=
    some (.indexBranchLT 16601 16501 (address 5) (address 9)) := by
  rw [program_split 4 (by decide),←beforeBlocks_length 4 (by decide)]
  simp [block]

theorem outer_guard_instruction : joinProgram[address 2]?=
    some (.indexBranchLT 16600 16500 (address 3) (address 11)) := by
  rw [program_split 2 (by decide),←beforeBlocks_length 2 (by decide)]
  simp [block]

theorem inner_bump_instruction : joinProgram[address 8]?=
    some (.indexAdd 16601 16601 16509 (address 4)) := by
  rw [program_split 8 (by decide),←beforeBlocks_length 8 (by decide)]
  simp [block]

theorem params_bump (L : Layout) (s : MachineState) (hc : Params L s) (counter one next : ℕ)
    (hCounter : 16600 ≤ counter) : Params L (countedLoopBump s counter one next) := by
  apply params_transfer L s _ hc
  intro i hi
  have hn : i≠counter := by dsimp only [paramSlot] at hi;omega
  simp only [countedLoopBump,Function.update_of_ne hn]

theorem body_execute (L : Layout) (row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 5) (hc : Params L s) (hp : Pointers L row col s)
    (hr : row<L.rows) (hcol : col<L.cols)
    (hAlpha : NLAToomWeightedAccumulate.inputValue s=1)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute joinProgram ticks s=some t ∧ ticks ≤ 22*addCount L row+13 ∧
      joinProgram[t.pc]?=some (.indexAdd 16601 16601 16509 (address 4)) ∧
      Params L t ∧ t.indices 16601=col ∧
      Pointers L row (col+1) (countedLoopBump t 16601 16509 (address 4)) ∧
      NLAToomWeightedAccumulate.inputValue t=1 ∧
      (∀ i<addCount L row,
        NLAToomWeightedAccumulate.complexWord t.memory (destinationPointer L row col) i=
          NLAToomWeightedAccumulate.complexWord s.memory (destinationPointer L row col) i+
          NLAToomWeightedAccumulate.complexWord s.memory (sourcePointer L row col) i) ∧
      (∀ z, z<L.output ∨ outputEnd L≤z → t.memory z=s.memory z) ∧
      (∀ i, 16700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ta,u,hea,hpu,hta,hcu,hptr,hAlphaU,hWords,hMem,hIdx,hReal⟩:=
    add_execute L row col s hpc hc hp hr hcol hAlpha hBefore
  have hKeeps : ∀ a∈pointerAssignments, ¬paramSlot (destination a) := by
    simp [pointerAssignments,destination,paramSlot]
  obtain ⟨t,hep,hpt,hct,hpm,hpr,hpi⟩:=assignments_execute L pointerAssignments 7 8
    (by decide) rfl hKeeps u hpu hcu
  have hep3 : execute joinProgram 3 u=some t := by simpa [pointerAssignments] using hep
  have he : execute joinProgram (ta+3) s=some t := by
    rw [execute_add,hea,Option.bind_some]
    exact hep3
  have hcuInitial : Params L {u with pc:=0}:=params_transfer L u _ hcu (fun _ _ => rfl)
  have hptrInitial : Pointers L row col {u with pc:=0}:=
    ⟨hptr.row_eq,hptr.col_eq,hptr.offset_eq,hptr.source_eq,hptr.destination_eq,hptr.count_eq⟩
  let p:=run pointerAssignments {u with pc:=0}
  have hAdvanced:=pointer_advanced L row col _ hcuInitial hptrInitial
  have hIndices : (countedLoopBump t 16601 16509 (address 4)).indices=
      (countedLoopBump p 16601 16509 (address 4)).indices := by
    simp only [countedLoopBump,hpi,p]
  have hpNext:=pointers_transfer L row (col+1) _ _ hAdvanced (fun i _ => congrFun hIndices i)
  have hCounter : t.indices 16601=col := by
    simp [hpi,pointerAssignments,run,applyAssignment,destination,value,hptr.col_eq]
  refine ⟨ta+3,t,he,by omega,?_,hct,hCounter,hpNext,?_,?_,?_,
    (execute_frames _ s _ he).1,(execute_frames _ s _ he).2⟩
  · rw [hpt]
    exact inner_bump_instruction
  · simpa only [NLAToomWeightedAccumulate.inputValue,hpr] using hAlphaU
  · intro i hi
    simpa only [hpm] using hWords i hi
  · intro z hz
    exact (congrFun hpm z).trans (hMem z hz)

end NLABatchedPolynomialJoinBody

