module

public import SpectralRegularisation.Implementation.BrentKungBlockMemoryWork

@[expose] public section

noncomputable section
namespace NLABrentKungGatherCalls
open DeterministicSpectralRegularisation NLANaturalIndexCode Matrix
open NLAExternalUniformMatrixBackend NLABrentKungBlockProgram NLABrentKungBlockSetup
open NLABrentKungBlockMemory NLAPaddedRectangularGather NLARectangularTileGeometry
open NLAMatrixMemoryRefinement

theorem prepared_high (backend : UniformBackend) (b next : ℕ) (assignments : List Assignment)
    (s : MachineState) (hBound : ∀ a∈assignments, destination a < 9000) :
    ∀ i, 9000 ≤ i → (prepared backend b next assignments s).indices i=s.indices i := by
  intro i hi
  apply prepared_index_frame
  intro a ha
  have h := hBound a ha
  omega

/-- The actual setup, padded-gather call and executed return instruction. -/
theorem gather_stage (backend : UniformBackend) (b first next k output : ℕ)
    (assignments : List Assignment) (hb : b<18) (hFirst : first<18)
    (hSetupBlock : block backend b=call backend b first (program assignments))
    (hGatherBlock : block backend first=call backend first next NLARectangularTileMachine.tileProgram)
    (s : MachineState) (hpc : s.pc=address backend b)
    (hCount : (prepared backend b first assignments s).indices 0=k)
    (hOutput : (prepared backend b first assignments s).indices 16=output)
    (hLayout : GatherLayout k (prepared backend b first assignments s))
    (hSeparate : (prepared backend b first assignments s).indices 15+
      2*(prepared backend b first assignments s).indices 20*(prepared backend b first assignments s).indices 21 ≤ output)
    (hBound : ∀ a∈assignments, destination a < 9000) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ final.pc=address backend next ∧
      ticks ≤ assignments.length+28*k*k+6 ∧
      (∀ i < k, ∀ j < k, readCell final.memory output k i j=
        paddedCell (prepared backend b first assignments s) i j) ∧
      (∀ x, (x < output ∨ output+2*k*k ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let t := prepared backend b first assignments s
  have hOutput' : t.indices 16=output := hOutput
  have hLayout' : GatherLayout k ({t with pc := 0}:MachineState) :=
    ⟨hLayout.rows,hLayout.columns,hLayout.rowOrigin,hLayout.columnOrigin⟩
  have hSetup := setup_execute backend b first assignments hb hSetupBlock s hpc
  have hSep : ({t with pc := 0}:MachineState).indices 15+
      2*({t with pc := 0}:MachineState).indices 20*({t with pc := 0}:MachineState).indices 21 ≤
      ({t with pc := 0}:MachineState).indices 16 := by rw [hOutput];exact hSeparate
  obtain ⟨ticks,result,hRun,hHalt,hPc,hClock,hValues,hMemory,hIndices,hRegisters⟩ :=
    padded_gather_correct k {t with pc := 0} rfl hCount hLayout' (Or.inl hSep)
  let final := callResult backend first next result
  have hCall : execute (rootProgram backend) (ticks+1) t=some final :=
    execute_call backend first next NLARectangularTileMachine.tileProgram hFirst hGatherBlock
      t result (prepared_pc backend b first assignments s) ticks hRun hHalt
  refine ⟨(assignments.length+1)+(ticks+1),final,?_,rfl,?_,?_,?_,?_,?_⟩
  · rw [execute_add,hSetup,Option.bind_some]
    exact hCall
  · omega
  · intro i hi j hj
    change readCell result.memory output k i j=paddedCell t i j
    have h := hValues i hi j hj
    change readCell result.memory (t.indices 16) k i j=paddedCell t i j at h
    simpa only [hOutput'] using h
  · intro x hx
    change result.memory x=s.memory x
    have h := hMemory x (by rw [hOutput'];exact hx)
    exact h.trans (congrFun (prepared_memory backend b first assignments s) x)
  · intro i hi
    change result.indices i=s.indices i
    exact (hIndices i (by omega)).trans (prepared_high backend b first assignments s hBound i hi)
  · intro i hi
    change result.registers i=s.registers i
    exact (hRegisters i (by omega)).trans (congrFun (prepared_registers backend b first assignments s) i)

theorem left_gather_trace (backend : UniformBackend) (k e a left chunk : ℕ) (s : MachineState)
    (hpc : s.pc=address backend 4) (hK : s.indices 9000=k) (hE : s.indices 9001=e)
    (hA : s.indices 9002=a) (hLeft : s.indices 9013=left) (hOffset : s.indices 9016=chunk*k)
    (hSeparate : a+2*k*e ≤ left) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ final.pc=address backend 6 ∧
      ticks ≤ 28*k*k+18 ∧
      readMatrix final.memory left k=NLABrentKungBlockProduct.leftBlock (readRect s.memory a k e) chunk ∧
      (∀ x, (x < left ∨ left+2*k*k ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let t := prepared backend 4 5 leftGatherAssignments s
  obtain ⟨hCount,hA',hLeft',hRows,hCols,hRow,hColumn,hLayout⟩ :=
    left_gather_values backend k e a left (chunk*k) s hK hE hA hLeft hOffset
  have hSep : t.indices 15+2*t.indices 20*t.indices 21 ≤ left := by
    rw [hA',hRows,hCols]
    exact hSeparate
  obtain ⟨ticks,final,hRun,hPc,hClock,hValues,hMemory,hIndices,hRegisters⟩ :=
    gather_stage backend 4 5 6 k left leftGatherAssignments (by decide) (by decide) rfl rfl s hpc
      hCount hLeft' hLayout hSep (by simp [leftGatherAssignments,destination])
  refine ⟨ticks,final,hRun,hPc,?_,?_,hMemory,hIndices,hRegisters⟩
  · change ticks ≤ 12+28*k*k+6 at hClock
    omega
  · have h := gathered_left k e a left chunk t final hA' hRows hCols hRow hColumn hValues
    simpa only [show t.memory=s.memory from prepared_memory backend 4 5 leftGatherAssignments s] using h

theorem right_gather_trace (backend : UniformBackend) (k e b right chunk : ℕ) (s : MachineState)
    (hpc : s.pc=address backend 6) (hK : s.indices 9000=k) (hE : s.indices 9001=e)
    (hB : s.indices 9003=b) (hRight : s.indices 9014=right) (hOffset : s.indices 9016=chunk*k)
    (hSeparate : b+2*e*k ≤ right) :
    ∃ ticks final, execute (rootProgram backend) ticks s=some final ∧ final.pc=address backend 8 ∧
      ticks ≤ 28*k*k+18 ∧
      readMatrix final.memory right k=NLABrentKungBlockProduct.rightBlock (readRect s.memory b e k) chunk ∧
      (∀ x, (x < right ∨ right+2*k*k ≤ x) → final.memory x=s.memory x) ∧
      (∀ i, 9000 ≤ i → final.indices i=s.indices i) ∧
      (∀ i, 32 ≤ i → final.registers i=s.registers i) := by
  let t := prepared backend 6 7 rightGatherAssignments s
  obtain ⟨hCount,hB',hRight',hRows,hCols,hRow,hColumn,hLayout⟩ :=
    right_gather_values backend k e b right (chunk*k) s hK hE hB hRight hOffset
  have hSep : t.indices 15+2*t.indices 20*t.indices 21 ≤ right := by
    rw [hB',hRows,hCols]
    exact hSeparate
  obtain ⟨ticks,final,hRun,hPc,hClock,hValues,hMemory,hIndices,hRegisters⟩ :=
    gather_stage backend 6 7 8 k right rightGatherAssignments (by decide) (by decide) rfl rfl s hpc
      hCount hRight' hLayout hSep (by simp [rightGatherAssignments,destination])
  refine ⟨ticks,final,hRun,hPc,?_,?_,hMemory,hIndices,hRegisters⟩
  · change ticks ≤ 12+28*k*k+6 at hClock
    omega
  · have h := gathered_right k e b right chunk t final hB' hRows hCols hRow hColumn hValues
    simpa only [show t.memory=s.memory from prepared_memory backend 6 7 rightGatherAssignments s] using h

end NLABrentKungGatherCalls
