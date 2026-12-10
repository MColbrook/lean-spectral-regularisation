module

public import SpectralRegularisation.Implementation.DenseSkinnyTileInputsWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyTileGathers
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLAPaddedRectangularGather
open NLAThinTileInputs NLAThinTileGathers NLADenseSkinnyTileInputs

theorem left_trace (n w a b A B C row inner : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row inner s) (hz : s.indices 1617 = 0)
    (hRow : s.indices 1615 = row*w) (hInner : s.indices 1616 = inner*w)
    (hSeparate : a+2*n*n ≤ A) :
    ∃ ticks final,
      ChainExecution [program NLADenseSkinnyTileInputs.leftArguments,NLARectangularTileMachine.tileProgram] s ticks final ∧
      ticks ≤ 28*w*w+17 ∧
      readMatrix final.memory A w = denseTile (readDense s.memory a n) row inner ∧
      (∀ x, x < A ∨ A+2*w*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  have hValues : GatherArguments w a A n n (row*w) (inner*w)
      (run NLADenseSkinnyTileInputs.leftArguments {s with pc := 0}) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
      simp [NLADenseSkinnyTileInputs.leftArguments,run,applyAssignment,value,destination,
        h.rows,h.width,h.left,h.leftTile,hRow,hInner,hz]
  have hFrame (i : ℕ) (hi : 1600 ≤ i) :
      (run NLADenseSkinnyTileInputs.leftArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [NLADenseSkinnyTileInputs.leftArguments,destination]
    omega
  obtain ⟨t,final,hTrace,ht,hValue,hm,hi,hr⟩ := gather_trace NLADenseSkinnyTileInputs.leftArguments
    w a A n n (row*w) (inner*w) s hValues hFrame (Or.inl hSeparate)
  refine ⟨t,final,hTrace,by simpa [NLADenseSkinnyTileInputs.leftArguments] using ht,?_,hm,hi,hr⟩
  rw [hValue]
  ext r c
  simp [denseTile,readDense,readMatrix_cell]

theorem right_trace (n w a b A B C row inner : ℕ) (s : MachineState)
    (h : Inputs n w a b A B C row inner s) (hz : s.indices 1617 = 0)
    (hInner : s.indices 1616 = inner*w) (hSeparate : b+2*n*w ≤ B) :
    ∃ ticks final,
      ChainExecution [program NLADenseSkinnyTileInputs.rightArguments,NLARectangularTileMachine.tileProgram] s ticks final ∧
      ticks ≤ 28*w*w+17 ∧ readMatrix final.memory B w = skinnyTile (readSkinny s.memory b n w) inner ∧
      (∀ x, x < B ∨ B+2*w*w ≤ x → final.memory x = s.memory x) ∧
      (∀ i, 1600 ≤ i → final.indices i = s.indices i) ∧
      (∀ i, 2 ≤ i → final.registers i = s.registers i) := by
  have hValues : GatherArguments w b B n w (inner*w) 0
      (run NLADenseSkinnyTileInputs.rightArguments {s with pc := 0}) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,⟨?_,?_,?_,?_⟩⟩ <;>
      simp [NLADenseSkinnyTileInputs.rightArguments,run,applyAssignment,value,destination,
        h.rows,h.width,h.right,h.rightTile,hInner,hz]
  have hFrame (i : ℕ) (hi : 1600 ≤ i) :
      (run NLADenseSkinnyTileInputs.rightArguments {s with pc := 0}).indices i = s.indices i := by
    apply run_index_outside
    simp [NLADenseSkinnyTileInputs.rightArguments,destination]
    omega
  obtain ⟨t,final,hTrace,ht,hValue,hm,hi,hr⟩ := gather_trace NLADenseSkinnyTileInputs.rightArguments
    w b B n w (inner*w) 0 s hValues hFrame (Or.inl hSeparate)
  refine ⟨t,final,hTrace,by simpa [NLADenseSkinnyTileInputs.rightArguments] using ht,?_,hm,hi,hr⟩
  rw [hValue]
  ext r c
  simp [skinnyTile,readSkinny,readLeft,c.isLt]

end NLADenseSkinnyTileGathers
