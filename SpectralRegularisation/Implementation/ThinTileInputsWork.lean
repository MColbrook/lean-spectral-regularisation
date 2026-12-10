module

public import SpectralRegularisation.Implementation.PaddedRectangularGatherWork
public import SpectralRegularisation.Implementation.ThinProductBlockingWork

@[expose] public section

noncomputable section
namespace NLAThinTileInputs
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry

def readLeft (memory : ℕ → ℝ) (a n w : ℕ) : Matrix (Fin n) (Fin w) ℂ :=
  fun r c => readCell memory a w r.val c.val

def readRight (memory : ℕ → ℝ) (b n w : ℕ) : Matrix (Fin w) (Fin n) ℂ :=
  fun r c => readCell memory b n r.val c.val

structure Inputs (n w a b A B C row column : ℕ) (s : MachineState) : Prop where
  rows : s.indices 1600 = n
  width : s.indices 1601 = w
  left : s.indices 1602 = a
  right : s.indices 1603 = b
  leftTile : s.indices 1607 = A
  rightTile : s.indices 1608 = B
  outputTile : s.indices 1609 = C
  row : s.indices 1613 = row
  column : s.indices 1614 = column

theorem Inputs.transfer {n w a b A B C row column : ℕ} {s t : MachineState}
    (h : Inputs n w a b A B C row column s)
    (hi : ∀ i, 1600 ≤ i → i ≤ 1614 → t.indices i = s.indices i) : Inputs n w a b A B C row column t := by
  constructor
  · exact (hi 1600 (by decide) (by decide)).trans h.rows
  · exact (hi 1601 (by decide) (by decide)).trans h.width
  · exact (hi 1602 (by decide) (by decide)).trans h.left
  · exact (hi 1603 (by decide) (by decide)).trans h.right
  · exact (hi 1607 (by decide) (by decide)).trans h.leftTile
  · exact (hi 1608 (by decide) (by decide)).trans h.rightTile
  · exact (hi 1609 (by decide) (by decide)).trans h.outputTile
  · exact (hi 1613 (by decide) (by decide)).trans h.row
  · exact (hi 1614 (by decide) (by decide)).trans h.column

def originArguments : List Assignment := [
  .literal 1617 0,.mul 1615 1613 1601,.mul 1616 1614 1601]

def leftArguments : List Assignment := [
  .add 0 1601 1617,.add 15 1602 1617,.add 16 1607 1617,
  .add 20 1600 1617,.add 21 1601 1617,.add 22 1615 1617,.literal 23 0,
  .add 24 1601 1617,.add 25 1601 1617,.literal 26 0,.literal 27 0]

def rightArguments : List Assignment := [
  .add 0 1601 1617,.add 15 1603 1617,.add 16 1608 1617,
  .add 20 1601 1617,.add 21 1600 1617,.literal 22 0,.add 23 1616 1617,
  .add 24 1601 1617,.add 25 1601 1617,.literal 26 0,.literal 27 0]

def multiplyArguments : List Assignment := [
  .add 1004 1601 1617,.add 1005 1607 1617,.add 1006 1608 1617,.add 1007 1609 1617]

def tileSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program originArguments,program leftArguments,NLARectangularTileMachine.tileProgram,
  program rightArguments,NLARectangularTileMachine.tileProgram,
  program multiplyArguments,NLAUniformMatrixRoot.rootProgram scheme]

def tilePairProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (tileSources scheme) 0 (programSize (tileSources scheme))++[.halt]

def tileClock (q R w : ℕ) : ℕ := NLAUniformMatrixRoot.rootClock q R w+56*w*w+44

theorem readMatrix_cell (memory : ℕ → ℝ) (base n : ℕ) (r c : Fin n) :
    readMatrix memory base n r c = readCell memory base n r.val c.val := by
  simp [readMatrix,NLAMatrixBlockGather.complexWord,readCell,address,Nat.mul_comm]

end NLAThinTileInputs
