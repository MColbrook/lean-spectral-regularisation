module

public import SpectralRegularisation.Implementation.ThinTileProductWork

@[expose] public section

noncomputable section
namespace NLADenseSkinnyTileInputs
open Matrix DeterministicSpectralRegularisation NLANaturalIndexCode NLAUniformMatrixScheduler
open NLAMatrixMemoryRefinement NLARectangularTileGeometry NLAThinTileInputs

def readDense (memory : ℕ → ℝ) (a n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  readMatrix memory a n

def readSkinny (memory : ℕ → ℝ) (b n w : ℕ) : Matrix (Fin n) (Fin w) ℂ :=
  readLeft memory b n w

def denseTile {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (row inner : ℕ) :
    Matrix (Fin w) (Fin w) ℂ := fun r c =>
  if h : row*w+r.val < n ∧ inner*w+c.val < n
  then A ⟨row*w+r.val,h.1⟩ ⟨inner*w+c.val,h.2⟩ else 0

def skinnyTile {n w : ℕ} (B : Matrix (Fin n) (Fin w) ℂ) (inner : ℕ) :
    Matrix (Fin w) (Fin w) ℂ := fun r c =>
  if h : inner*w+r.val < n then B ⟨inner*w+r.val,h⟩ c else 0

def contribution {n w : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin w) ℂ) (row inner : ℕ) : Matrix (Fin w) (Fin w) ℂ :=
  denseTile A row inner*skinnyTile B inner

def leftArguments : List Assignment := [
  .add 0 1601 1617,.add 15 1602 1617,.add 16 1607 1617,
  .add 20 1600 1617,.add 21 1600 1617,.add 22 1615 1617,.add 23 1616 1617,
  .add 24 1601 1617,.add 25 1601 1617,.literal 26 0,.literal 27 0]

def rightArguments : List Assignment := [
  .add 0 1601 1617,.add 15 1603 1617,.add 16 1608 1617,
  .add 20 1600 1617,.add 21 1601 1617,.add 22 1616 1617,.literal 23 0,
  .add 24 1601 1617,.add 25 1601 1617,.literal 26 0,.literal 27 0]

def tileSources {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : List Program := [
  program originArguments,program leftArguments,NLARectangularTileMachine.tileProgram,
  program rightArguments,NLARectangularTileMachine.tileProgram,
  program multiplyArguments,NLAUniformMatrixRoot.rootProgram scheme]

def tilePairProgram {q R : ℕ} (scheme : NLAFixedRankMatrix.Scheme q R) : Program :=
  chainCode (tileSources scheme) 0 (programSize (tileSources scheme))++[.halt]

theorem readDense_low_frame (before after : ℕ → ℝ) (a n stop : ℕ)
    (hEnd : a+2*n*n ≤ stop) (hLow : ∀ x, x < stop → after x = before x) :
    readDense after a n = readDense before a n :=
  NLAMatrixPaddingMemory.readMatrix_low_frame before after a n stop hEnd hLow

theorem readSkinny_low_frame (before after : ℕ → ℝ) (a n w stop : ℕ)
    (hEnd : a+2*n*w ≤ stop) (hLow : ∀ x, x < stop → after x = before x) :
    readSkinny after a n w = readSkinny before a n w :=
  NLAThinTileProduct.readLeft_low_frame before after a n w stop hEnd hLow

end NLADenseSkinnyTileInputs
