module

public import SpectralRegularisation.Implementation.BatchedPolynomialJoinControlWork
public import SpectralRegularisation.Implementation.BatchedPolynomialJoinReadyWork

@[expose] public section

noncomputable section
namespace NLABatchedPolynomialJoinAddPhysical
open DeterministicSpectralRegularisation NLANaturalIndexCode
open NLABatchedPolynomialJoinProgram NLABatchedPolynomialJoinData
open NLABatchedPolynomialJoinControl NLABatchedPolynomialJoinReady

theorem add_execute_physical (L : Layout) (row col : ℕ) (s : MachineState)
    (hpc : s.pc=address 5) (hc : Params L s) (hp : Pointers L row col s)
    (hr : row<L.rows) (hcol : col<L.cols)
    (hAlpha : NLAToomWeightedAccumulate.inputValue s=1)
    (hBefore : L.source+inputWords L ≤ L.output) :
    ∃ ticks t, execute joinProgram ticks s=some t ∧ t.pc=address 7 ∧
      ticks ≤ 22*addCount L row+10 ∧ Params L t ∧ Pointers L row col t ∧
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
  have hKeeps : ∀ a∈addAssignments, ¬paramSlot (destination a) := by
    simp [addAssignments,destination,paramSlot]
  obtain ⟨ready,hs,hpr,hcr,hsm,hsr,hidx⟩:=assignments_execute L addAssignments 5 6
    (by decide) rfl hKeeps s hpc hc
  have hcInitial : Params L {s with pc:=0}:=params_transfer L s _ hc (fun _ _ => rfl)
  have hpInitial : Pointers L row col {s with pc:=0}:=
    ⟨hp.row_eq,hp.col_eq,hp.offset_eq,hp.source_eq,hp.destination_eq,hp.count_eq⟩
  have hReady : ready.indices 0=addCount L row ∧ ready.indices 16=sourcePointer L row col ∧
      ready.indices 17=destinationPointer L row col := by
    simpa only [hidx] using add_ready L row col {s with pc:=0} hcInitial hpInitial
  have hpReady:=pointers_transfer L row col (run addAssignments {s with pc:=0}) ready
    (add_pointers L row col _ hpInitial) (fun i _ => congrFun hidx i)
  have hAlphaReady : NLAToomWeightedAccumulate.inputValue {ready with pc:=0}=1 := by
    simpa only [NLAToomWeightedAccumulate.inputValue,hsr] using hAlpha
  have hSeparate : sourcePointer L row col+2*addCount L row ≤ destinationPointer L row col :=
    (source_cell_before L row col hr hcol).trans (hBefore.trans (destination_after L row col))
  obtain ⟨ta,u,hea,hha,hpu,hw,hm,h0,hia,hra,hta⟩:=
    NLAToomWeightedAccumulate.accumulateProgram_correct (addCount L row) (sourcePointer L row col)
      (destinationPointer L row col) 1 {ready with pc:=0} rfl hReady.1 hReady.2.1 hReady.2.2
      hAlphaReady (Or.inr hSeparate)
  have hCall:=execute_call 6 7 NLAToomWeightedAccumulate.accumulateProgram (by decide)
    rfl ready u hpr ta hea hha
  have hExec : execute joinProgram (4+(ta+1)) s=some (callResult 6 7 u) := by
    rw [execute_add,show execute joinProgram 4 s=some ready by simpa [addAssignments] using hs,
      Option.bind_some]
    exact hCall
  refine ⟨4+(ta+1),callResult 6 7 u,hExec,rfl,by omega,?_,?_,?_,?_,?_,?_,
    (execute_frames _ s _ hExec).1,(execute_frames _ s _ hExec).2⟩
  · apply params_transfer L ready _ hcr
    intro i hi
    exact hia i (by dsimp only [paramSlot] at hi;omega)
  · exact pointers_transfer L row col ready _ hpReady (fun i hi => hia i (by omega))
  · have hAlphaU : NLAToomWeightedAccumulate.inputValue u=1 := by
      have hEq : NLAToomWeightedAccumulate.inputValue u=
          NLAToomWeightedAccumulate.inputValue {ready with pc:=0} := by
        apply Complex.ext <;> simp [NLAToomWeightedAccumulate.inputValue,hra 8 (by omega),hra 9 (by omega)]
      exact hEq.trans hAlphaReady
    simpa only [NLAToomWeightedAccumulate.inputValue,callResult,relocateState] using hAlphaU
  · intro i hi
    simpa only [hsm,one_mul,callResult,relocateState] using hw i hi
  · intro z hz
    exact (hm z hz).trans (congrFun hsm z)
  · intro z hz
    have hLocal : z<destinationPointer L row col ∨ destinationPointer L row col+2*addCount L row≤z := by
      by_cases hZero : addCount L row=0
      · omega
      · have hEnd:=destination_cell_before L row col hcol (by omega)
        have hStart:=destination_after L row col
        omega
    exact (hm z hLocal).trans (congrFun hsm z)

end NLABatchedPolynomialJoinAddPhysical

