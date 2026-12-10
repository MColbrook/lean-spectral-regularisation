module

public import SpectralRegularisation.Implementation.BatchedPolynomialJoinAddPhysicalWork
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinBodyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialJoinBodyPhysical
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData
open NLABatchedPolynomialJoinControl NLABatchedPolynomialJoinReady NLABatchedPolynomialJoinBody

theorem body_execute_physical (L : Layout) (row col : ℕ) (s : MachineState)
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
      (∀ z, z<destinationPointer L row col ∨ destinationPointer L row col+2*addCount L row≤z →
        t.memory z=s.memory z) ∧
      (∀ z, z<L.output ∨ outputEnd L≤z → t.memory z=s.memory z) ∧
      (∀ i, 16700 ≤ i → t.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → t.registers i=s.registers i) := by
  obtain ⟨ta,u,hea,hpu,hta,hcu,hptr,hAlphaU,hWords,hPhysical,hMem,hIdx,hReal⟩:=
    NLABatchedPolynomialJoinAddPhysical.add_execute_physical L row col s hpc hc hp hr hcol hAlpha hBefore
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
  refine ⟨ta+3,t,he,by omega,?_,hct,hCounter,hpNext,?_,?_,?_,?_,
    (execute_frames _ s _ he).1,(execute_frames _ s _ he).2⟩
  · rw [hpt]
    exact inner_bump_instruction
  · simpa only [NLAToomWeightedAccumulate.inputValue,hpr] using hAlphaU
  · intro i hi
    simpa only [hpm] using hWords i hi
  · intro z hz
    exact (congrFun hpm z).trans (hPhysical z hz)
  · intro z hz
    exact (congrFun hpm z).trans (hMem z hz)


end NLABatchedPolynomialJoinBodyPhysical
