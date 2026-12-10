module

public import SpectralRegularisation.Implementation.ThinTileInputsWork

@[expose] public section

noncomputable section
namespace NLAThinTileGathers
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLAPaddedRectangularGather NLAThinTileInputs

structure GatherArguments (side source output rows columns row column : ℕ) (s : MachineState) : Prop where
  count : s.indices 0 = side
  source_eq : s.indices 15 = source
  output_eq : s.indices 16 = output
  rows_eq : s.indices 20 = rows
  columns_eq : s.indices 21 = columns
  row_eq : s.indices 22 = row
  column_eq : s.indices 23 = column
  layout : GatherLayout side s

/-- This generic call lemma is instantiated below by the concrete charged
argument assignments; its premises are register equalities, not array values
or a supplied machine trace. -/
theorem gather_trace (args : List Assignment) (side source output rows columns row column : ℕ)
    (s : MachineState)
    (h : GatherArguments side source output rows columns row column (run args {s with pc := 0}))
    (hArgsFrame : ∀ i, 1600 ≤ i → (run args {s with pc := 0}).indices i = s.indices i)
    (hSeparate : source+2*rows*columns ≤ output ∨ output+2*side*side ≤ source) :
    ∃ ticks final, ChainExecution [program args,NLARectangularTileMachine.tileProgram] s ticks final ∧
      ticks ≤ 28*side*side+args.length+6 ∧
      readMatrix final.memory output side =
        (fun r c => if row+r.val < rows ∧ column+c.val < columns then
          readCell s.memory source columns (row+r.val) (column+c.val) else 0) ∧
      (∀ x, x < output ∨ output+2*side*side ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  let arguments := run args {s with pc := 0}
  change GatherArguments side source output rows columns row column arguments at h
  obtain ⟨heArgs,hhArgs,hpArgs⟩ := program_correct args {s with pc := 0} rfl
  have hMemory : arguments.memory = s.memory := run_memory _ _
  have hReal : arguments.registers = s.registers := run_reals _ _
  have hLayout : GatherLayout side {arguments with pc := 0} :=
    ⟨h.layout.rows,h.layout.columns,h.layout.rowOrigin,h.layout.columnOrigin⟩
  have hSeparateReady : arguments.indices 15+2*arguments.indices 20*arguments.indices 21 ≤ arguments.indices 16 ∨
      arguments.indices 16+2*side*side ≤ arguments.indices 15 := by
    change (run args {s with pc := 0}).indices 15+2*(run args {s with pc := 0}).indices 20*
      (run args {s with pc := 0}).indices 21 ≤ (run args {s with pc := 0}).indices 16 ∨ _
    rw [h.source_eq,h.rows_eq,h.columns_eq,h.output_eq]
    exact hSeparate
  obtain ⟨t,final,he,hh,hp,ht,hValue,hm,hi,hr⟩ := padded_gather_correct side {arguments with pc := 0}
    rfl h.count hLayout hSeparateReady
  change ∀ r < side, ∀ c < side, readCell final.memory (arguments.indices 16) side r c = paddedCell arguments r c at hValue
  rw [h.output_eq] at hValue
  change ∀ x, x < arguments.indices 16 ∨ arguments.indices 16+2*side*side ≤ x → final.memory x = arguments.memory x at hm
  rw [h.output_eq] at hm
  have hTail := ChainExecution.cons NLARectangularTileMachine.tileProgram [] arguments final final t 0 he hh (ChainExecution.nil final)
  have hTrace := ChainExecution.cons (program args) _ s arguments final args.length _ heArgs hhArgs hTail
  refine ⟨args.length+1+(t+1+0),final,hTrace,by omega,?_,?_,?_,?_⟩
  · ext r c
    rw [readMatrix_cell,hValue r r.isLt c c.isLt]
    simp only [paddedCell,h.row_eq,h.column_eq,h.rows_eq,h.columns_eq,h.source_eq,hMemory]
  · intro x hx
    have hm' := hm x hx
    exact hm'.trans (congrFun hMemory x)
  · intro i hi'
    exact (hi i (by omega)).trans (hArgsFrame i hi')
  · intro i hi'
    exact (hr i hi').trans (congrFun hReal i)

theorem origins_trace (n w a b A B C row column : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row column s) :
    ∃ final, ChainExecution [program originArguments] s 4 final ∧ Inputs n w a b A B C row column final ∧
      final.indices 1615 = row*w ∧ final.indices 1616 = column*w ∧ final.indices 1617 = 0 ∧
      final.memory = s.memory ∧ final.registers = s.registers ∧
      (∀ i, 1600 ≤ i → i ≤ 1614 → final.indices i = s.indices i) ∧
      (∀ i, 1630 ≤ i → final.indices i = s.indices i) := by
  let final := run originArguments {s with pc := 0}
  obtain ⟨he,hh,hp⟩ := program_correct originArguments {s with pc := 0} rfl
  have hi (i : ℕ) (hi' : 1600 ≤ i) (hi'' : i ≤ 1614) : final.indices i = s.indices i := by
    apply run_index_outside
    simp [originArguments,destination]
    omega
  have hValues : final.indices 1615 = row*w ∧ final.indices 1616 = column*w ∧ final.indices 1617 = 0 := by
    simp [final,originArguments,run,applyAssignment,value,destination,h.width,h.row,h.column]
  refine ⟨final,?_,h.transfer hi,hValues.1,hValues.2.1,hValues.2.2,run_memory _ _,run_reals _ _,hi,?_⟩
  · exact ChainExecution.cons _ [] s final final 3 0 he hh (ChainExecution.nil final)
  · intro i hi'
    apply run_index_outside
    simp [originArguments,destination]
    omega

theorem left_trace (n w a b A B C row column : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row column s) (hz : s.indices 1617 = 0) (hRow : s.indices 1615 = row*w)
    (hSeparate : a+2*n*w ≤ A) :
    ∃ ticks final, ChainExecution [program leftArguments,NLARectangularTileMachine.tileProgram] s ticks final ∧
      ticks ≤ 28*w*w+17 ∧ readMatrix final.memory A w = NLAThinProductBlocking.leftTile (readLeft s.memory a n w) row ∧
      (∀ x, x < A ∨ A+2*w*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  have hValues : GatherArguments w a A n w (row*w) 0 (run leftArguments {s with pc := 0}) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
      simp [leftArguments,run,applyAssignment,value,destination,h.rows,h.width,h.left,h.leftTile,hRow,hz]
  have hFrame (i : ℕ) (hi : 1600 ≤ i) : (run leftArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [leftArguments,destination]
    omega
  obtain ⟨t,final,hTrace,ht,hValue,hm,hi,hr⟩ := gather_trace leftArguments w a A n w (row*w) 0 s hValues hFrame (Or.inl hSeparate)
  refine ⟨t,final,hTrace,by simpa [leftArguments] using ht,?_,hm,hi,hr⟩
  rw [hValue]
  ext r c
  simp [NLAThinProductBlocking.leftTile,readLeft,c.isLt]

theorem right_trace (n w a b A B C row column : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row column s) (hz : s.indices 1617 = 0) (hColumn : s.indices 1616 = column*w)
    (hSeparate : b+2*w*n ≤ B) :
    ∃ ticks final, ChainExecution [program rightArguments,NLARectangularTileMachine.tileProgram] s ticks final ∧
      ticks ≤ 28*w*w+17 ∧ readMatrix final.memory B w = NLAThinProductBlocking.rightTile (readRight s.memory b n w) column ∧
      (∀ x, x < B ∨ B+2*w*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  have hValues : GatherArguments w b B w n 0 (column*w) (run rightArguments {s with pc := 0}) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
      simp [rightArguments,run,applyAssignment,value,destination,h.rows,h.width,h.right,h.rightTile,hColumn,hz]
  have hFrame (i : ℕ) (hi : 1600 ≤ i) : (run rightArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [rightArguments,destination]
    omega
  obtain ⟨t,final,hTrace,ht,hValue,hm,hi,hr⟩ := gather_trace rightArguments w b B w n 0 (column*w) s hValues hFrame (Or.inl hSeparate)
  refine ⟨t,final,hTrace,by simpa [rightArguments] using ht,?_,hm,hi,hr⟩
  rw [hValue]
  ext r c
  simp [NLAThinProductBlocking.rightTile,readRight,r.isLt]

end NLAThinTileGathers
